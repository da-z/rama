CC = gcc
CFLAGS = -O2 -Wall -Wextra -Wno-unused-parameter -std=c11 $(shell pkg-config --cflags freetype2)
LIBS = -lglfw -lvulkan $(shell pkg-config --libs freetype2) -lpng -lm

.PHONY: all clean

all: rune-gpu

shaders_spv.h: uber.vert uber.frag
	glslc -O uber.vert -o .uber.vert.spv
	glslc -O uber.frag -o .uber.frag.spv
	python3 -c 'import struct; v=open(".uber.vert.spv","rb").read(); f=open(".uber.frag.spv","rb").read(); vw=struct.unpack("<%dI"%(len(v)//4),v); fw=struct.unpack("<%dI"%(len(f)//4),f); open("shaders_spv.h.tmp","w").write("static const uint32_t UBER_VERT_SPV[] = {" + ",".join(str(x)+"U" for x in vw) + "};\nstatic const uint32_t UBER_FRAG_SPV[] = {" + ",".join(str(x)+"U" for x in fw) + "};\n")'
	mv shaders_spv.h.tmp shaders_spv.h
	rm -f .uber.vert.spv .uber.frag.spv

rune-gpu: rune_gpu.c rune_vk.h shaders_spv.h
	$(CC) $(CFLAGS) rune_gpu.c -o rune-gpu $(LIBS)

clean:
	rm -f rune-gpu shaders_spv.h shaders_spv.h.tmp .uber.vert.spv .uber.frag.spv
