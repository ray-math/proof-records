import ProofLab.Erdos1011N41StructuredGraphBridge
import ProofLab.Erdos1011ConcreteRelabel
namespace ProofLab.Erdos1011N41
def erdos1011N41R1013Model29Edges : List (Nat × Nat) := [(0,1), (0,3), (0,5), (0,6), (0,9), (1,2), (1,4), (1,7), (1,8), (2,3), (2,6), (3,4), (3,7), (3,8), (4,5), (4,9), (5,6), (5,7), (5,8), (7,9)]
def erdos1011N41R1013Model29U : List Nat := [1, 2, 4, 5, 8, 10, 16, 17, 20, 21, 32, 34, 36, 40, 42, 64, 66, 72, 74, 80, 128, 129, 132, 133, 144, 145, 148, 149, 192, 208, 256, 257, 260, 261, 272, 273, 276, 277, 320, 336, 384, 385, 388, 389, 400, 401, 404, 405, 448, 464, 512, 514, 516, 520, 522, 544, 546, 548, 552, 554, 576, 578, 584, 586, 768, 772, 832]
def R1013Model29OrbitPerm : Equiv.Perm (Fin 10) := erdos1011ExplicitPerm ![0, 1, 2, 3, 4, 5, 6, 8, 7, 9] ![0, 1, 2, 3, 4, 5, 6, 8, 7, 9] (by decide) (by decide)
end ProofLab.Erdos1011N41
