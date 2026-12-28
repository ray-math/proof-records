import ProofLab.Erdos1011N41StructuredGraphBridge
import ProofLab.Erdos1011ConcreteRelabel
namespace ProofLab.Erdos1011N41
def erdos1011N41R255Model27Edges : List (Nat × Nat) := [(0,1), (0,3), (0,4), (0,8), (0,9), (1,2), (1,5), (2,3), (2,8), (2,9), (3,4), (3,5), (3,7), (4,6), (5,8), (5,9), (6,8), (6,9), (7,8), (7,9)]
def erdos1011N41R255Model27U : List Nat := [1, 2, 4, 5, 8, 10, 16, 18, 20, 32, 33, 36, 37, 48, 52, 64, 65, 66, 68, 69, 72, 74, 96, 97, 100, 101, 128, 129, 130, 132, 133, 144, 146, 148, 160, 161, 164, 165, 176, 180, 192, 193, 194, 196, 197, 224, 225, 228, 229, 256, 258, 264, 266, 272, 274, 512, 514, 520, 522, 528, 530, 768, 770, 776, 778, 784, 786]
def R255Model27OrbitPerm : Equiv.Perm (Fin 10) := erdos1011ExplicitPerm ![0, 1, 2, 3, 4, 7, 5, 6, 8, 9] ![0, 1, 2, 3, 4, 6, 7, 5, 8, 9] (by decide) (by decide)
end ProofLab.Erdos1011N41
