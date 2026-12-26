import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range349Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range349Table : List Erdos1011PriceWitness := [
  ⟨349, 1, 6, 4, 40⟩,
  ⟨349, 4, 6, 4, 40⟩,
  ⟨349, 5, 6, 6, 66⟩,
  ⟨349, 8, 6, 6, 40⟩,
  ⟨349, 9, 4, 6, 64⟩,
  ⟨349, 16, 6, 4, 40⟩,
  ⟨349, 17, 6, 6, 64⟩,
  ⟨349, 20, 6, 6, 64⟩,
  ⟨349, 21, 5, 6, 80⟩,
  ⟨349, 64, 6, 4, 40⟩,
  ⟨349, 68, 6, 6, 64⟩,
  ⟨349, 72, 4, 6, 64⟩,
  ⟨349, 80, 6, 6, 66⟩,
  ⟨349, 84, 5, 6, 80⟩,
  ⟨349, 256, 6, 6, 40⟩,
  ⟨349, 257, 4, 6, 64⟩,
  ⟨349, 260, 4, 6, 64⟩,
  ⟨349, 261, 4, 8, 76⟩,
  ⟨349, 264, 4, 8, 58⟩,
  ⟨349, 265, 4, 8, 70⟩,
  ⟨349, 272, 4, 6, 64⟩,
  ⟨349, 273, 4, 8, 74⟩,
  ⟨349, 276, 4, 8, 74⟩,
  ⟨349, 277, 4, 8, 80⟩,
  ⟨349, 320, 4, 6, 64⟩,
  ⟨349, 324, 4, 8, 74⟩,
  ⟨349, 328, 4, 8, 70⟩,
  ⟨349, 336, 4, 8, 76⟩,
  ⟨349, 340, 4, 8, 80⟩,
  ⟨350, 2, 6, 4, 42⟩,
  ⟨350, 4, 6, 6, 42⟩,
  ⟨350, 8, 6, 6, 42⟩,
  ⟨350, 10, 6, 6, 68⟩,
  ⟨350, 16, 6, 4, 42⟩,
  ⟨350, 18, 6, 6, 66⟩,
  ⟨350, 20, 6, 6, 68⟩,
  ⟨350, 64, 6, 2, 40⟩,
  ⟨350, 66, 6, 4, 66⟩,
  ⟨350, 68, 6, 6, 66⟩,
  ⟨350, 72, 6, 6, 66⟩,
  ⟨350, 74, 5, 6, 82⟩,
  ⟨350, 80, 6, 4, 66⟩,
  ⟨350, 82, 6, 6, 80⟩,
  ⟨350, 84, 5, 6, 82⟩,
  ⟨350, 256, 6, 6, 42⟩,
  ⟨350, 258, 6, 6, 68⟩,
  ⟨350, 260, 4, 8, 64⟩,
  ⟨350, 264, 4, 8, 64⟩,
  ⟨350, 266, 4, 8, 76⟩,
  ⟨350, 272, 6, 6, 68⟩,
  ⟨350, 274, 4, 8, 80⟩,
  ⟨350, 276, 4, 8, 76⟩,
  ⟨350, 320, 6, 6, 66⟩,
  ⟨350, 322, 4, 6, 82⟩,
  ⟨350, 324, 4, 8, 76⟩,
  ⟨350, 328, 4, 8, 76⟩,
  ⟨350, 330, 4, 8, 82⟩,
  ⟨350, 336, 4, 6, 82⟩,
  ⟨350, 338, 4, 8, 86⟩,
  ⟨350, 340, 4, 8, 82⟩]

theorem erdos1011PriceS9A5L7Range349Keys : erdos1011PriceS9A5L7Range349Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range349Domain 349 2 := by decide +kernel

theorem erdos1011PriceS9A5L7Range349Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range349Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range349 {R J : Nat}
    (hR : 349 ≤ R ∧ R < 351) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range349Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range349Keys erdos1011PriceS9A5L7Range349Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range349
