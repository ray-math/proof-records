import ProofLab.Erdos1011PriceN41FreshS8L5TypeBoundChunk0
import ProofLab.Erdos1011PriceN41FreshS8L5TypeBoundChunk1

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5TypeBoundReps : List (Nat × Nat) := erdos1011PriceN41FreshS8L5TypeBoundChunk0Reps ++ erdos1011PriceN41FreshS8L5TypeBoundChunk1Reps
def erdos1011PriceN41FreshS8L5TypeBoundTypes : List (Nat × Nat × Nat) := erdos1011PriceN41FreshS8L5TypeBoundChunk0Types ++ erdos1011PriceN41FreshS8L5TypeBoundChunk1Types

theorem erdos1011PriceN41FreshS8L5TypeBoundType (p : Nat × Nat) (t : Nat) (hp : p ∈ erdos1011PriceN41FreshS8L5TypeBoundReps)
    (ht : if p.1 = 255 then t = 1 else 2 ≤ t)
    (hprice : ∀ a b : Nat, a < 11 → b < 21 →
      2 * (39 : Int) + 2 * t ≤ (erdos1011Row (erdos1011CapUniverse 8 5 5) p.1 p.2 a b : Int) + 2 * 13) :
    (p.1,p.2,t) ∈ erdos1011PriceN41FreshS8L5TypeBoundTypes := by
  rw [erdos1011PriceN41FreshS8L5TypeBoundReps,List.mem_append] at hp
  rw [erdos1011PriceN41FreshS8L5TypeBoundTypes,List.mem_append]
  rcases hp with h0 | h1
  · exact Or.inl (erdos1011PriceN41FreshS8L5TypeBoundChunk0Type p t h0 ht hprice)
  · exact Or.inr (erdos1011PriceN41FreshS8L5TypeBoundChunk1Type p t h1 ht hprice)

#print axioms erdos1011PriceN41FreshS8L5TypeBoundType

end ProofLab.Erdos1011N41
