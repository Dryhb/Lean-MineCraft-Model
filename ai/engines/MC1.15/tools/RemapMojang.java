// Remaps the obfuscated vanilla 1.15.2 server jar to Mojang names using the official ProGuard mapping (server.txt).
// Own tool on the JDK's internal ASM. Member lookups walk the class hierarchy of the jar (ProGuard lists members on the
// declaring class only). Non-mapped classes (libraries) and resources are copied unchanged.
// Usage: java --add-exports java.base/jdk.internal.org.objectweb.asm=ALL-UNNAMED
//   --add-exports java.base/jdk.internal.org.objectweb.asm.commons=ALL-UNNAMED RemapMojang in.jar server.txt out.jar
import java.io.*; import java.nio.file.*; import java.util.*; import java.util.zip.*;
import jdk.internal.org.objectweb.asm.*; import jdk.internal.org.objectweb.asm.commons.*;
public class RemapMojang {
  static Map<String,String> cls = new HashMap<>(); // obf internal -> mojang internal
  static Map<String,String> mojToObf = new HashMap<>();
  static Map<String,String> fld = new HashMap<>(), mth = new HashMap<>(); // "obfOwner.obfName[desc]" -> mojang name
  static Map<String,String[]> supers = new HashMap<>();
  static String objDesc(String t) { // mojang java type -> obf descriptor
    int dims = 0; while (t.endsWith("[]")) { dims++; t = t.substring(0, t.length() - 2); }
    String d;
    switch (t) { case "int": d="I"; break; case "long": d="J"; break; case "boolean": d="Z"; break; case "byte": d="B"; break;
      case "char": d="C"; break; case "short": d="S"; break; case "float": d="F"; break; case "double": d="D"; break; case "void": d="V"; break;
      default: String i = t.replace('.', '/'); String o = mojToObf.get(i); d = "L" + (o != null ? o : i) + ";"; }
    return "[".repeat(dims) + d;
  }
  static String find(Map<String,String> m, String owner, String key, boolean isMth) {
    String v = m.get(owner + "." + key); if (v != null) return v;
    String[] s = supers.get(owner); if (s == null) return null;
    for (String p : s) { if (p == null) continue; v = find(m, p, key, isMth); if (v != null) return v; }
    return null;
  }
  public static void main(String[] a) throws Exception {
    List<String> lines = Files.readAllLines(Paths.get(a[1]));
    String cur = null;
    for (String l : lines) if (!l.startsWith("#") && !l.startsWith(" ") && l.endsWith(":")) {
      String[] p = l.substring(0, l.length() - 1).split(" -> "); String m = p[0].replace('.', '/'), o = p[1].replace('.', '/');
      cls.put(o, m); mojToObf.put(m, o); }
    for (String l : lines) {
      if (l.startsWith("#") || l.isEmpty()) continue;
      if (!l.startsWith(" ")) { cur = mojToObf.get(l.substring(0, l.indexOf(" ->")).replace('.', '/')); continue; }
      String[] p = l.trim().split(" -> "); String left = p[0], obf = p[1];
      int par = left.indexOf('(');
      if (par < 0) { String name = left.substring(left.lastIndexOf(' ') + 1); fld.put(cur + "." + obf, name); }
      else {
        String head = left.substring(0, par); String args = left.substring(par + 1, left.length() - 1);
        String[] hp = head.split(" "); String ret = hp[hp.length - 2 >= 0 ? hp.length - 2 : 0]; String name = hp[hp.length - 1];
        if (ret.contains(":")) ret = ret.substring(ret.lastIndexOf(':') + 1);
        StringBuilder d = new StringBuilder("(");
        if (!args.isEmpty()) for (String t : args.split(",")) d.append(objDesc(t));
        d.append(')').append(objDesc(ret));
        mth.put(cur + "." + obf + d, name);
      }
    }
    // pass 1: read hierarchy
    try (ZipFile z = new ZipFile(a[0])) {
      for (Enumeration<? extends ZipEntry> e = z.entries(); e.hasMoreElements();) { ZipEntry en = e.nextElement();
        if (!en.getName().endsWith(".class")) continue;
        ClassReader r = new ClassReader(z.getInputStream(en).readAllBytes());
        String[] s = new String[1 + r.getInterfaces().length]; s[0] = r.getSuperName(); System.arraycopy(r.getInterfaces(), 0, s, 1, s.length - 1);
        supers.put(r.getClassName(), s); }
      Remapper rm = new Remapper() {
        public String map(String n) { String m = cls.get(n); return m != null ? m : n; }
        public String mapFieldName(String o, String n, String d) { String v = find(fld, o, n, false); return v != null ? v : n; }
        public String mapMethodName(String o, String n, String d) { String v = find(mth, o, n + d, true); return v != null ? v : n; }
      };
      try (ZipOutputStream out = new ZipOutputStream(new FileOutputStream(a[2]))) {
        for (Enumeration<? extends ZipEntry> e = z.entries(); e.hasMoreElements();) { ZipEntry en = e.nextElement();
          if (en.isDirectory() || en.getName().startsWith("META-INF/")&&(en.getName().endsWith(".SF")||en.getName().endsWith(".RSA")||en.getName().endsWith(".DSA"))) continue;
          byte[] b = z.getInputStream(en).readAllBytes(); String name = en.getName();
          if (name.endsWith(".class")) {
            String in = name.substring(0, name.length() - 6);
            if (cls.containsKey(in)) { ClassReader r = new ClassReader(b); ClassWriter w = new ClassWriter(0);
              r.accept(new ClassRemapper(w, rm), 0); b = w.toByteArray(); name = cls.get(in) + ".class"; }
          }
          out.putNextEntry(new ZipEntry(name)); out.write(b); out.closeEntry(); }
      }
    }
    System.out.println("classes " + cls.size() + " fields " + fld.size() + " methods " + mth.size());
  }
}
