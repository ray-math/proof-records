import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range349Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range349Table : List Erdos1011PriceWitness := [
  ⟨349, 1, 6, 4, 38⟩,
  ⟨349, 4, 6, 4, 38⟩,
  ⟨349, 5, 4, 6, 60⟩,
  ⟨349, 8, 4, 6, 36⟩,
  ⟨349, 9, 4, 6, 54⟩,
  ⟨349, 16, 6, 4, 38⟩,
  ⟨349, 17, 4, 6, 58⟩,
  ⟨349, 20, 4, 6, 58⟩,
  ⟨349, 21, 4, 6, 70⟩,
  ⟨349, 64, 6, 2, 36⟩,
  ⟨349, 65, 4, 4, 58⟩,
  ⟨349, 68, 4, 4, 58⟩,
  ⟨349, 69, 4, 6, 70⟩,
  ⟨349, 72, 4, 6, 54⟩,
  ⟨349, 73, 3, 6, 64⟩,
  ⟨349, 80, 4, 4, 60⟩,
  ⟨349, 81, 4, 6, 68⟩,
  ⟨349, 84, 4, 6, 68⟩,
  ⟨349, 85, 4, 6, 74⟩,
  ⟨349, 256, 6, 4, 38⟩,
  ⟨349, 260, 4, 6, 58⟩,
  ⟨349, 264, 4, 6, 54⟩,
  ⟨349, 272, 4, 6, 58⟩,
  ⟨349, 276, 4, 6, 66⟩,
  ⟨349, 320, 4, 4, 60⟩,
  ⟨349, 324, 4, 6, 68⟩,
  ⟨349, 328, 4, 6, 66⟩,
  ⟨349, 336, 4, 6, 70⟩,
  ⟨349, 340, 4, 6, 72⟩,
  ⟨350, 2, 6, 4, 40⟩,
  ⟨350, 4, 6, 6, 40⟩,
  ⟨350, 8, 6, 6, 40⟩,
  ⟨350, 10, 4, 6, 60⟩,
  ⟨350, 16, 6, 4, 40⟩,
  ⟨350, 18, 4, 6, 64⟩,
  ⟨350, 20, 4, 6, 60⟩,
  ⟨350, 64, 6, 2, 38⟩,
  ⟨350, 66, 6, 4, 62⟩,
  ⟨350, 68, 4, 6, 60⟩,
  ⟨350, 72, 4, 6, 60⟩,
  ⟨350, 74, 4, 6, 70⟩,
  ⟨350, 80, 6, 4, 64⟩,
  ⟨350, 82, 4, 6, 74⟩,
  ⟨350, 84, 4, 6, 72⟩,
  ⟨350, 256, 6, 2, 38⟩,
  ⟨350, 258, 6, 4, 64⟩,
  ⟨350, 260, 4, 6, 60⟩,
  ⟨350, 264, 4, 6, 60⟩,
  ⟨350, 266, 4, 6, 72⟩,
  ⟨350, 272, 6, 4, 62⟩,
  ⟨350, 274, 4, 6, 74⟩,
  ⟨350, 276, 4, 6, 70⟩,
  ⟨350, 320, 6, 4, 60⟩,
  ⟨350, 322, 4, 4, 76⟩,
  ⟨350, 324, 4, 6, 70⟩,
  ⟨350, 328, 4, 6, 70⟩,
  ⟨350, 330, 4, 6, 76⟩,
  ⟨350, 336, 4, 4, 76⟩,
  ⟨350, 338, 4, 6, 78⟩,
  ⟨350, 340, 4, 6, 76⟩]

theorem erdos1011PriceS9A4L9Range349Keys : erdos1011PriceS9A4L9Range349Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range349Domain 349 2 := by decide +kernel

theorem erdos1011PriceS9A4L9Range349Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range349Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range349 {R J : Nat}
    (hR : 349 ≤ R ∧ R < 351) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range349Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range349Keys erdos1011PriceS9A4L9Range349Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range349
