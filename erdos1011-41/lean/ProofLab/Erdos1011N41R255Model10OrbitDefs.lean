import ProofLab.Erdos1011N41StructuredGraphBridge
import ProofLab.Erdos1011ConcreteRelabel
namespace ProofLab.Erdos1011N41
def erdos1011N41R255Model10Edges : List (Nat × Nat) := [(0,1), (0,4), (0,8), (0,9), (1,2), (1,5), (1,7), (2,3), (2,4), (2,8), (2,9), (3,4), (3,7), (4,5), (5,8), (5,9), (6,8), (6,9), (7,8), (7,9)]
def erdos1011N41R255Model10U : List Nat := [1, 2, 4, 5, 8, 9, 10, 16, 18, 32, 33, 36, 37, 40, 41, 64, 65, 66, 68, 69, 72, 73, 74, 80, 82, 96, 97, 100, 101, 104, 105, 128, 129, 132, 133, 144, 160, 161, 164, 165, 192, 193, 196, 197, 208, 224, 225, 228, 229, 256, 258, 264, 266, 272, 274, 512, 514, 520, 522, 528, 530, 768, 770, 776, 778, 784, 786]
def R255Model10OrbitPerm : Equiv.Perm (Fin 10) := erdos1011ExplicitPerm ![2, 1, 0, 4, 3, 6, 7, 5, 8, 9] ![2, 1, 0, 4, 3, 7, 5, 6, 8, 9] (by decide) (by decide)
end ProofLab.Erdos1011N41
