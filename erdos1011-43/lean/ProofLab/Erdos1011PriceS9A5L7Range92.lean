import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range92Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range92Table : List Erdos1011PriceWitness := [
  ⟨92, 4, 8, 8, 38⟩,
  ⟨92, 8, 8, 10, 36⟩,
  ⟨92, 16, 8, 8, 38⟩,
  ⟨92, 20, 8, 8, 56⟩,
  ⟨92, 64, 8, 6, 38⟩,
  ⟨92, 68, 8, 8, 54⟩,
  ⟨92, 72, 8, 10, 54⟩,
  ⟨92, 80, 8, 8, 56⟩,
  ⟨92, 84, 8, 10, 58⟩,
  ⟨93, 1, 8, 6, 42⟩,
  ⟨93, 4, 8, 6, 42⟩,
  ⟨93, 5, 8, 8, 68⟩,
  ⟨93, 8, 6, 8, 42⟩,
  ⟨93, 9, 6, 8, 62⟩,
  ⟨93, 16, 8, 6, 42⟩,
  ⟨93, 17, 8, 8, 66⟩,
  ⟨93, 20, 8, 8, 66⟩,
  ⟨93, 21, 6, 8, 78⟩,
  ⟨93, 64, 8, 6, 42⟩,
  ⟨93, 68, 8, 8, 66⟩,
  ⟨93, 72, 6, 8, 62⟩,
  ⟨93, 80, 8, 8, 68⟩,
  ⟨93, 84, 6, 8, 78⟩,
  ⟨94, 2, 8, 6, 44⟩,
  ⟨94, 4, 8, 8, 44⟩,
  ⟨94, 8, 8, 8, 44⟩,
  ⟨94, 10, 6, 8, 70⟩,
  ⟨94, 16, 8, 6, 44⟩,
  ⟨94, 18, 8, 8, 68⟩,
  ⟨94, 20, 6, 8, 70⟩,
  ⟨94, 64, 8, 4, 42⟩,
  ⟨94, 66, 8, 6, 68⟩,
  ⟨94, 68, 8, 8, 68⟩,
  ⟨94, 72, 8, 8, 68⟩,
  ⟨94, 74, 6, 8, 80⟩,
  ⟨94, 80, 8, 6, 68⟩,
  ⟨94, 82, 8, 8, 78⟩,
  ⟨94, 84, 6, 8, 80⟩,
  ⟨95, 1, 6, 6, 44⟩,
  ⟨95, 2, 6, 6, 44⟩,
  ⟨95, 4, 6, 6, 44⟩,
  ⟨95, 5, 6, 8, 70⟩,
  ⟨95, 8, 6, 6, 44⟩,
  ⟨95, 9, 6, 8, 70⟩,
  ⟨95, 10, 6, 8, 70⟩,
  ⟨95, 16, 6, 4, 44⟩,
  ⟨95, 17, 6, 6, 70⟩,
  ⟨95, 18, 6, 6, 70⟩,
  ⟨95, 20, 6, 6, 70⟩,
  ⟨95, 21, 5, 8, 86⟩,
  ⟨95, 64, 6, 4, 44⟩,
  ⟨95, 66, 6, 6, 70⟩,
  ⟨95, 68, 6, 6, 70⟩,
  ⟨95, 72, 6, 6, 70⟩,
  ⟨95, 74, 5, 8, 86⟩,
  ⟨95, 80, 6, 6, 70⟩,
  ⟨95, 82, 6, 8, 86⟩,
  ⟨95, 84, 6, 8, 86⟩,
  ⟨96, 32, 10, 10, 20⟩,
  ⟨96, 64, 10, 10, 20⟩,
  ⟨97, 1, 10, 8, 30⟩,
  ⟨97, 32, 10, 8, 30⟩,
  ⟨97, 33, 10, 10, 40⟩,
  ⟨97, 64, 8, 10, 30⟩,
  ⟨98, 2, 10, 8, 28⟩,
  ⟨98, 32, 8, 10, 28⟩,
  ⟨98, 34, 8, 10, 38⟩,
  ⟨98, 64, 8, 8, 30⟩,
  ⟨98, 66, 8, 10, 40⟩,
  ⟨99, 1, 8, 8, 36⟩,
  ⟨99, 2, 8, 8, 36⟩,
  ⟨99, 32, 8, 8, 36⟩,
  ⟨99, 33, 8, 10, 54⟩,
  ⟨99, 34, 8, 8, 54⟩,
  ⟨99, 64, 8, 8, 36⟩,
  ⟨99, 66, 8, 10, 54⟩]

theorem erdos1011PriceS9A5L7Range92Keys : erdos1011PriceS9A5L7Range92Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range92Domain 92 8 := by decide +kernel

theorem erdos1011PriceS9A5L7Range92Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range92Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range92 {R J : Nat}
    (hR : 92 ≤ R ∧ R < 100) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range92Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range92Keys erdos1011PriceS9A5L7Range92Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range92
