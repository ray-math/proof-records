import ProofLab.Erdos1011N41StructuredGraphBridge
import ProofLab.Erdos1011ConcreteRelabel
namespace ProofLab.Erdos1011N41
def erdos1011N41R255Model8Edges : List (Nat × Nat) := [(0,1), (0,4), (0,8), (0,9), (1,2), (1,5), (1,6), (2,3), (2,4), (2,8), (2,9), (3,4), (3,6), (4,5), (5,8), (5,9), (6,8), (6,9), (7,8), (7,9)]
def erdos1011N41R255Model8U : List Nat := [1, 2, 4, 5, 8, 9, 10, 16, 18, 32, 33, 36, 37, 40, 41, 64, 65, 68, 69, 80, 96, 97, 100, 101, 128, 129, 130, 132, 133, 136, 137, 138, 144, 146, 160, 161, 164, 165, 168, 169, 192, 193, 196, 197, 208, 224, 225, 228, 229, 256, 258, 264, 266, 272, 274, 512, 514, 520, 522, 528, 530, 768, 770, 776, 778, 784, 786]
def R255Model8OrbitPerm : Equiv.Perm (Fin 10) := erdos1011ExplicitPerm ![2, 1, 0, 4, 3, 6, 5, 7, 8, 9] ![2, 1, 0, 4, 3, 6, 5, 7, 8, 9] (by decide) (by decide)
end ProofLab.Erdos1011N41
