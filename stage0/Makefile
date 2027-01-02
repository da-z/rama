CC = clang
CFLAGS = -std=c23 -D_GNU_SOURCE -O3 -march=x86-64-v3 -Wall -Wextra -Wno-unused-parameter -rdynamic
LDFLAGS = -ldl -lm -lpthread

SRCS = lex.c parse.c modules.c derive.c fmt.c ext.c cache.c sema.c proof.c codegen_spirv.c gpu_vk.c codegen_x64.c codegen_targets.c main.c

all: rama ramac0

rama: $(SRCS) rama.h ir_x64.c ir_multi.c proof_lia.h proof_bv.h
	$(CC) $(CFLAGS) $(SRCS) -o rama $(LDFLAGS)

ramac0: rama
	ln -sf rama ramac0

clean:
	rm -f rama ramac0
