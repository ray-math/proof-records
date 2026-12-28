import ProofLab.Erdos1011N41StructuredGraphBridge
import ProofLab.Erdos1011ConcreteRelabel
namespace ProofLab.Erdos1011N41
def erdos1011N41R255Model38Edges : List (Nat × Nat) := [(0,1), (0,3), (0,4), (0,8), (0,9), (1,2), (1,5), (1,6), (2,3), (2,8), (2,9), (3,4), (4,5), (4,6), (5,8), (5,9), (6,8), (6,9), (7,8), (7,9)]
def erdos1011N41R255Model38U : List Nat := [1, 2, 4, 5, 8, 10, 16, 18, 20, 32, 33, 36, 37, 40, 64, 65, 68, 69, 72, 96, 97, 100, 101, 104, 128, 129, 130, 132, 133, 136, 138, 144, 146, 148, 160, 161, 164, 165, 168, 192, 193, 196, 197, 200, 224, 225, 228, 229, 232, 256, 258, 264, 266, 272, 274, 512, 514, 520, 522, 528, 530, 768, 770, 776, 778, 784, 786]
def R255Model38OrbitPerm : Equiv.Perm (Fin 10) := erdos1011ExplicitPerm ![0, 1, 2, 3, 4, 6, 7, 5, 8, 9] ![0, 1, 2, 3, 4, 7, 5, 6, 8, 9] (by decide) (by decide)
end ProofLab.Erdos1011N41
