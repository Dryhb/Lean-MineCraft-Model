// (Copied from MC1.12; used here for 1.8.9 with mcp_map_1_8/mcp.srg = MCP 1.8.9 joined.srg + stable_22.)
// Remaps the obfuscated vanilla 1.12.2 server jar to MCP names (notch -> MCP srg built from the public MCP 1.12.2
// joined.srg + mcp_stable-39 csv files). Own tool on the JDK's internal ASM; method/field lookups walk the class
// hierarchy of the jar (srg lists members on the declaring class only). Library classes in the jar are copied unchanged.
// Usage: java --add-exports java.base/jdk.internal.org.objectweb.asm=ALL-UNNAMED --add-exports
//   java.base/jdk.internal.org.objectweb.asm.commons=ALL-UNNAMED Remap in.jar mcp.srg out.jar
import java.io.*; import java.nio.file.*; import java.util.*; import java.util.zip.*;
import jdk.internal.org.objectweb.asm.*; import jdk.internal.org.objectweb.asm.commons.*;
public class Remap {
  static Map<String,String> cls = new HashMap<>(), fld = new HashMap<>();
  static Map<String,String[]> supers = new HashMap<>();
  public static void main(String[] a) throws Exception {
    for (String l : Files.readAllLines(Paths.get(a[1]))) {
      String[] p = l.trim().split(" ");
      if (p[0].equals("CL:")) cls.put(p[1], p[2]);
      else if (p[0].equals("FD:")) { int j=p[2].lastIndexOf('/'); fld.put(p[1], p[2].substring(j+1)); }
      else if (p[0].equals("MD:")) { int j=p[3].lastIndexOf('/'); mthK.put(p[1]+" "+p[2], p[3].substring(j+1)); }
    }
    Map<String,byte[]> files = new LinkedHashMap<>();
    try (ZipInputStream z = new ZipInputStream(new FileInputStream(a[0]))) {
      ZipEntry e; while ((e = z.getNextEntry()) != null) if (!e.isDirectory()) files.put(e.getName(), z.readAllBytes());
    }
    for (Map.Entry<String,byte[]> f : files.entrySet()) if (f.getKey().endsWith(".class")) {
      ClassReader r = new ClassReader(f.getValue());
      String[] s = new String[r.getInterfaces().length+1]; s[0]=r.getSuperName();
      System.arraycopy(r.getInterfaces(),0,s,1,s.length-1); supers.put(r.getClassName(), s);
    }
    Remapper rm = new Remapper() {
      public String map(String n) { String m = cls.get(n); return m != null ? m : n; }
      String find(String owner, String key, Map<String,String> t, boolean method) {
        if (owner == null) return null;
        String v = t.get(owner + "/" + key); if (v != null) return v;
        String[] s = supers.get(owner); if (s == null) return null;
        for (String x : s) { v = find(x, key, t, method); if (v != null) return v; }
        return null;
      }
      public String mapMethodName(String o, String n, String d) { String v = find(o, n + " " + d, mthK, true); return v != null ? v : n; }
      public String mapFieldName(String o, String n, String d) { String v = find(o, n, fld, false); return v != null ? v : n; }
      public String mapInvokeDynamicMethodName(String n, String d) { return n; }
    };
    try (ZipOutputStream z = new ZipOutputStream(new FileOutputStream(a[2]))) {
      for (Map.Entry<String,byte[]> f : files.entrySet()) {
        String n = f.getKey(); byte[] b = f.getValue();
        if (n.endsWith(".class")) {
          ClassReader r = new ClassReader(b); ClassWriter w = new ClassWriter(0);
          r.accept(new ClassRemapper(w, rm), 0); b = w.toByteArray();
          n = rm.map(n.substring(0, n.length()-6)) + ".class";
        } else if (n.startsWith("META-INF/") && (n.endsWith(".SF") || n.endsWith(".RSA"))) continue;
        z.putNextEntry(new ZipEntry(n)); z.write(b); z.closeEntry();
      }
    }
  }
  static Map<String,String> mthK = new HashMap<>();
  static { }
}
