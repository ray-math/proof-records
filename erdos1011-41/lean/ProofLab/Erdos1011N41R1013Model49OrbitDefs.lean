import ProofLab.Erdos1011N41StructuredGraphBridge
import ProofLab.Erdos1011ConcreteRelabel
namespace ProofLab.Erdos1011N41
def erdos1011N41R1013Model49Edges : List (Nat × Nat) := [(0,1), (0,3), (0,6), (1,2), (1,4), (1,7), (1,8), (2,3), (2,5), (2,9), (3,4), (3,7), (3,8), (4,5), (4,6), (4,9), (5,6), (5,7), (5,8), (7,9)]
def erdos1011N41R1013Model49U : List Nat := [1, 2, 4, 5, 8, 10, 16, 17, 20, 21, 32, 33, 34, 40, 42, 64, 66, 68, 72, 74, 128, 129, 132, 133, 144, 145, 148, 149, 192, 196, 256, 257, 260, 261, 272, 273, 276, 277, 320, 324, 384, 385, 388, 389, 400, 401, 404, 405, 448, 452, 512, 513, 514, 520, 522, 544, 545, 546, 552, 554, 576, 578, 584, 586, 768, 769, 832]
def R1013Model49OrbitPerm : Equiv.Perm (Fin 10) := erdos1011ExplicitPerm ![4, 3, 2, 1, 0, 6, 5, 8, 7, 9] ![4, 3, 2, 1, 0, 6, 5, 8, 7, 9] (by decide) (by decide)
end ProofLab.Erdos1011N41
