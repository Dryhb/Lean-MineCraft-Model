/* example.c: drive the MC1.12 harness from C through pipes (any language works the same way: start harness.sh, write one
   JSON request per line to its stdin, read one JSON response per line from its stdout).
   Build: cc -O2 -o example example.c ; run from this folder: ./example */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <sys/wait.h>

static FILE *to, *from;
static char line[1 << 22];
static const char *call(const char *req) {   /* send one request, return the response line */
  fprintf(to, "%s\n", req); fflush(to);
  if (!fgets(line, sizeof line, from)) { fprintf(stderr, "harness closed\n"); exit(1); }
  return line;
}
int main(void) {
  int in[2], out[2]; if (pipe(in) || pipe(out)) return 1;
  pid_t pid = fork();
  if (pid == 0) { dup2(in[0], 0); dup2(out[1], 1); close(in[1]); close(out[0]); execl("../harness.sh", "harness.sh", (char *)0); _exit(127); }
  close(in[0]); close(out[1]); to = fdopen(in[1], "w"); from = fdopen(out[0], "r");
  if (!fgets(line, sizeof line, from)) return 1;            /* {"ok":true,"ready":...} */
  call("{\"cmd\":\"reset\"}");
  call("{\"cmd\":\"set\",\"x\":0,\"y\":100,\"z\":0,\"block\":\"piston\",\"props\":{\"facing\":\"east\"}}");
  call("{\"cmd\":\"set\",\"x\":1,\"y\":100,\"z\":0,\"block\":\"sandstone\"}");
  call("{\"cmd\":\"place\",\"x\":0,\"y\":100,\"z\":1,\"block\":\"redstone_block\"}");   /* trigger */
  for (int t = 0; t < 3; t++) {
    const char *r = call("{\"cmd\":\"tick\",\"n\":1,\"region\":[-1,99,-1,3,101,2]}");
    printf("tick %d: %.200s...\n", t + 1, r);
  }
  call("{\"cmd\":\"quit\"}");
  waitpid(pid, 0, 0);
  return 0;
}
