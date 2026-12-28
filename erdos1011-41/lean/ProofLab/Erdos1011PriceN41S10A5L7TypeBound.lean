import ProofLab.Erdos1011PriceN41S10A5L7TypeBoundPart0
import ProofLab.Erdos1011PriceN41S10A5L7TypeBoundPart1
import ProofLab.Erdos1011PriceN41S10A5L7TypeBoundPart2
import ProofLab.Erdos1011PriceN41S10A5L7TypeBoundPart3
import ProofLab.Erdos1011PriceN41S10A5L7TypeBoundPart4

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7TypeBoundType (p : Nat × Nat) (t : Nat) (hp : p ∈ erdos1011PriceN41S10A5L7TypeBoundReps)
    (ht : if p.1 = 1023 then t = 1 else 2 ≤ t)
    (hprice : ∀ a b : Nat, a < 11 → b < 21 →
      2 * (71 : Int) + 2 * t ≤ (erdos1011Row (erdos1011CapUniverse 10 7 5) p.1 p.2 a b : Int) + 2 * 21) :
    (p.1,p.2,t) ∈ erdos1011PriceN41S10A5L7TypeBoundTypes := by
  change p ∈ (erdos1011PriceN41S10A5L7TypeBoundPart0Reps ++ (erdos1011PriceN41S10A5L7TypeBoundPart1Reps ++ (erdos1011PriceN41S10A5L7TypeBoundPart2Reps ++ (erdos1011PriceN41S10A5L7TypeBoundPart3Reps ++ erdos1011PriceN41S10A5L7TypeBoundPart4Reps)))) at hp
  rcases List.mem_append.mp hp with h | hp
  · exact erdos1011PriceN41S10A5L7TypeBoundPart0Type p t h ht hprice
  rcases List.mem_append.mp hp with h | hp
  · exact erdos1011PriceN41S10A5L7TypeBoundPart1Type p t h ht hprice
  rcases List.mem_append.mp hp with h | hp
  · exact erdos1011PriceN41S10A5L7TypeBoundPart2Type p t h ht hprice
  rcases List.mem_append.mp hp with h | hp
  · exact erdos1011PriceN41S10A5L7TypeBoundPart3Type p t h ht hprice
  exact erdos1011PriceN41S10A5L7TypeBoundPart4Type p t hp ht hprice
#print axioms erdos1011PriceN41S10A5L7TypeBoundType

end ProofLab.Erdos1011N41
