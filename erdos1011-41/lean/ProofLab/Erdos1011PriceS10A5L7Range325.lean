import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range325Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range325Table : List Erdos1011PriceWitness := [
  ⟨325, 1, 10, 8, 40⟩,
  ⟨325, 4, 10, 8, 38⟩,
  ⟨325, 5, 10, 10, 60⟩,
  ⟨325, 64, 10, 10, 40⟩,
  ⟨325, 68, 10, 10, 60⟩,
  ⟨325, 256, 8, 10, 40⟩,
  ⟨325, 257, 8, 10, 56⟩,
  ⟨325, 260, 8, 10, 58⟩,
  ⟨325, 261, 8, 10, 58⟩,
  ⟨325, 320, 8, 10, 54⟩,
  ⟨325, 324, 8, 10, 56⟩,
  ⟨326, 2, 10, 8, 40⟩,
  ⟨326, 4, 10, 10, 40⟩,
  ⟨326, 64, 10, 8, 38⟩,
  ⟨326, 66, 10, 10, 60⟩,
  ⟨326, 68, 10, 10, 60⟩,
  ⟨326, 256, 8, 10, 40⟩,
  ⟨326, 258, 8, 10, 56⟩,
  ⟨326, 260, 8, 10, 54⟩,
  ⟨326, 320, 8, 10, 58⟩,
  ⟨326, 322, 8, 10, 58⟩,
  ⟨326, 324, 8, 10, 56⟩,
  ⟨327, 1, 8, 8, 46⟩,
  ⟨327, 2, 8, 8, 46⟩,
  ⟨327, 4, 8, 8, 46⟩,
  ⟨327, 5, 8, 10, 72⟩,
  ⟨327, 64, 8, 8, 46⟩,
  ⟨327, 66, 8, 10, 72⟩,
  ⟨327, 68, 8, 8, 72⟩,
  ⟨327, 256, 8, 8, 46⟩,
  ⟨327, 257, 8, 10, 70⟩,
  ⟨327, 258, 8, 10, 70⟩,
  ⟨327, 260, 8, 10, 72⟩,
  ⟨327, 261, 8, 10, 80⟩,
  ⟨327, 320, 8, 10, 72⟩,
  ⟨327, 322, 8, 10, 80⟩,
  ⟨327, 324, 8, 10, 82⟩,
  ⟨328, 8, 10, 10, 30⟩,
  ⟨328, 64, 10, 10, 30⟩,
  ⟨328, 72, 10, 10, 40⟩,
  ⟨328, 256, 10, 10, 30⟩,
  ⟨328, 264, 8, 10, 40⟩,
  ⟨328, 320, 8, 10, 40⟩,
  ⟨328, 328, 0, 10, 30⟩,
  ⟨329, 1, 10, 10, 40⟩,
  ⟨329, 8, 10, 8, 40⟩,
  ⟨329, 9, 10, 10, 60⟩,
  ⟨329, 64, 10, 10, 40⟩,
  ⟨329, 72, 10, 10, 60⟩,
  ⟨329, 256, 10, 10, 40⟩,
  ⟨329, 257, 8, 10, 58⟩,
  ⟨329, 264, 8, 10, 60⟩,
  ⟨329, 265, 8, 10, 58⟩,
  ⟨329, 320, 8, 10, 58⟩,
  ⟨329, 328, 8, 10, 58⟩,
  ⟨330, 2, 10, 8, 38⟩,
  ⟨330, 8, 10, 8, 40⟩,
  ⟨330, 10, 10, 8, 60⟩,
  ⟨330, 64, 10, 8, 40⟩,
  ⟨330, 66, 10, 8, 60⟩,
  ⟨330, 72, 10, 8, 60⟩,
  ⟨330, 74, 10, 10, 60⟩,
  ⟨330, 256, 8, 10, 38⟩,
  ⟨330, 258, 8, 10, 56⟩,
  ⟨330, 264, 8, 10, 54⟩,
  ⟨330, 266, 8, 10, 56⟩,
  ⟨330, 320, 8, 10, 54⟩,
  ⟨330, 322, 8, 10, 56⟩,
  ⟨330, 328, 6, 10, 52⟩,
  ⟨330, 330, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L7Range325Keys : erdos1011PriceS10A5L7Range325Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range325Domain 325 6 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range325Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range325Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range325 {R J : Nat}
    (hR : 325 ≤ R ∧ R < 331) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range325Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range325Keys erdos1011PriceS10A5L7Range325Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range325
