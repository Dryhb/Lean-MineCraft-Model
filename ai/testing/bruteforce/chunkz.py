"""Stored form of a `chunks.data` blob. Plain: a zlib stream of one outcome byte per index (always readable with zlib.decompress).
Packed ("UMZ2" + zlib(zlib stream), older) or sparse ("UMZ3", below): the sparse range workers build a zlib stream of mostly-255 bytes, which deflate cannot shrink below ~1/1000
(a 64M-index range = 280 KB of repeated pieces); compressing that stream again makes it ~300 bytes. Readers use unz(); never zlib.decompress."""
import struct, zlib
import numpy as np
MAGIC = b"UMZ2"
SPARSE = b"UMZ3"   # sparse form: n (uint64), k (uint32), k x uint32 offsets, k x outcome byte; every other index is 255; zlib-compressed. Built without any dense array.
def unz(b):
    b = bytes(b)
    if b[:4] == SPARSE:
        r = zlib.decompress(b[4:]); n, k = struct.unpack_from("<QI", r); a = np.full(n, 255, np.uint8)
        a[np.frombuffer(r, np.uint32, k, 12)] = np.frombuffer(r, np.uint8, k, 12 + 4 * k); return a.tobytes()
    return zlib.decompress(zlib.decompress(b[4:])) if b[:4] == MAGIC else zlib.decompress(b)
def pack(z): return MAGIC + zlib.compress(z, 9)
def pack_sparse(n, offs, vals):
    return SPARSE + zlib.compress(struct.pack("<QI", n, len(offs)) + np.asarray(offs, np.uint32).tobytes() + np.asarray(vals, np.uint8).tobytes(), 1)

def sparse(b):
    """-> (n, offsets int64, values uint8) of the non-255 indices of a chunk; no dense array for the sparse form (a chunk can span 2^30 indices)."""
    b = bytes(b)
    if b[:4] == SPARSE:
        r = zlib.decompress(b[4:]); n, k = struct.unpack_from("<QI", r)
        return n, np.frombuffer(r, np.uint32, k, 12).astype(np.int64), np.frombuffer(r, np.uint8, k, 12 + 4 * k)
    a = np.frombuffer(unz(b), np.uint8); nz = np.flatnonzero(a != 255); return len(a), nz.astype(np.int64), a[nz]
def at(sp, off):
    """outcome byte at offset off of a chunk given by sparse(): 255 when it is not listed."""
    n, offs, vals = sp; j = int(np.searchsorted(offs, off)); return int(vals[j]) if j < len(offs) and offs[j] == off else 255
