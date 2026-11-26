"""Cross-check the pair-energy derivatives using SymPy."""
import sympy as sp

u = sp.symbols("u")
a, b, c4, d4, s, x = sp.symbols("a b c4 d4 s x")
near = sp.diff(sp.exp(-s*x*x), x, 2)
assert sp.expand(near * sp.exp(s*x*x)) == 4*s*s*x*x - 2*s

displacement = sp.Matrix([1, 0, -1, 0])
pairs = ((i, j) for i in range(4) for j in range(i+1, 4))
change = 0
for i, j in pairs:
    opposite = (j-i == 2)
    dx = u * (displacement[i] - displacement[j])
    second, fourth = (b, d4) if opposite else (a, c4)
    change -= (-1)**(i+j) * (second*dx**2/2 + fourth*dx**4/24)/2
assert sp.expand(change - (a-b)*u**2 - (c4-4*d4)*u**4/12) == 0

row = sp.Matrix([[2*a-b, -a, b, -a]]) / 2
matrix = sp.Matrix.vstack(*(sp.Matrix([row.tolist()[0][-j:] + row.tolist()[0][:-j]])
                            for j in range(4)))
for mode, eigenvalue in enumerate((0, a-b, 2*a, a-b)):
    vector = sp.Matrix([sp.I**(mode*j) for j in range(4)])
    assert (matrix*vector - eigenvalue*vector).applyfunc(sp.simplify) == sp.zeros(4, 1)
print("Gaussian derivatives, quartic pair expansion and all four modes verified.")
