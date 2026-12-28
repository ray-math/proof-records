import ProofLab.Erdos1011N41StructuredGraphBridge
import ProofLab.Erdos1011ConcreteRelabel
namespace ProofLab.Erdos1011N41
def erdos1011N41R255Model30Edges : List (Nat × Nat) := [(0,1), (0,4), (0,8), (0,9), (1,2), (1,7), (2,3), (2,4), (2,8), (2,9), (3,4), (3,5), (4,6), (4,7), (5,8), (5,9), (6,8), (6,9), (7,8), (7,9)]
def erdos1011N41R255Model30U : List Nat := [1, 2, 4, 5, 8, 9, 10, 16, 18, 32, 33, 34, 36, 37, 48, 50, 64, 65, 66, 68, 69, 72, 73, 74, 96, 97, 98, 100, 101, 128, 129, 132, 133, 136, 137, 160, 161, 164, 165, 192, 193, 196, 197, 200, 201, 224, 225, 228, 229, 256, 258, 264, 266, 272, 274, 512, 514, 520, 522, 528, 530, 768, 770, 776, 778, 784, 786]
def R255Model30OrbitPerm : Equiv.Perm (Fin 10) := erdos1011ExplicitPerm ![2, 1, 0, 4, 3, 5, 6, 7, 8, 9] ![2, 1, 0, 4, 3, 5, 6, 7, 8, 9] (by decide) (by decide)
end ProofLab.Erdos1011N41
