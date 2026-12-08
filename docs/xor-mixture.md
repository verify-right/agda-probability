# XOR with an independent fixed-weight word

`Probability.XorMixture.weighted-kernel` sums the exact fixed-input XOR
kernel over an arbitrary finite weighted list of prior words. Each prior word
is paired with every fixed-weight word, so the new word is uniform on its
shell and independent of the prior input. After normalization, the two sides
are the same XOR-weight probability. The prior input need not be uniform
conditional on its weight.

This gives a conditional form of the corrected final-shell transition for
[ePrint 2026/795](https://eprint.iacr.org/2026/795), provided the fresh
fixed-weight word remains independent after the conditioning used. It does
not justify applying the hypergeometric kernel to two arbitrary cyclic
products. The kernel itself is `Probability.XorKernel.xor-kernel`.
