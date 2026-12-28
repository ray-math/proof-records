import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range597Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range597Table : List Erdos1011PriceWitness := [
  ⟨597, 1, 8, 6, 40⟩,
  ⟨597, 4, 8, 6, 38⟩,
  ⟨597, 5, 8, 6, 64⟩,
  ⟨597, 16, 8, 6, 38⟩,
  ⟨597, 17, 8, 6, 62⟩,
  ⟨597, 20, 8, 6, 60⟩,
  ⟨597, 21, 8, 6, 72⟩,
  ⟨597, 64, 8, 6, 40⟩,
  ⟨597, 65, 8, 6, 64⟩,
  ⟨597, 68, 8, 6, 62⟩,
  ⟨597, 69, 8, 6, 72⟩,
  ⟨597, 80, 8, 6, 64⟩,
  ⟨597, 81, 8, 6, 72⟩,
  ⟨597, 84, 8, 6, 72⟩,
  ⟨597, 85, 8, 8, 64⟩,
  ⟨597, 512, 6, 8, 36⟩,
  ⟨597, 513, 6, 8, 54⟩,
  ⟨597, 516, 6, 8, 56⟩,
  ⟨597, 517, 4, 8, 62⟩,
  ⟨597, 528, 6, 8, 56⟩,
  ⟨597, 529, 4, 8, 62⟩,
  ⟨597, 532, 6, 8, 64⟩,
  ⟨597, 533, 4, 8, 58⟩,
  ⟨597, 576, 6, 8, 54⟩,
  ⟨597, 577, 4, 8, 56⟩,
  ⟨597, 580, 4, 8, 62⟩,
  ⟨597, 581, 4, 8, 52⟩,
  ⟨597, 592, 4, 8, 62⟩,
  ⟨597, 593, 4, 8, 52⟩,
  ⟨597, 596, 4, 8, 58⟩,
  ⟨598, 2, 8, 8, 40⟩,
  ⟨598, 4, 8, 6, 40⟩,
  ⟨598, 16, 8, 4, 38⟩,
  ⟨598, 18, 6, 6, 64⟩,
  ⟨598, 20, 8, 6, 64⟩,
  ⟨598, 64, 8, 6, 38⟩,
  ⟨598, 66, 6, 8, 64⟩,
  ⟨598, 68, 8, 6, 62⟩,
  ⟨598, 80, 8, 6, 60⟩,
  ⟨598, 82, 6, 8, 72⟩,
  ⟨598, 84, 8, 8, 72⟩,
  ⟨598, 512, 6, 8, 38⟩,
  ⟨598, 514, 6, 8, 54⟩,
  ⟨598, 516, 6, 8, 56⟩,
  ⟨598, 528, 6, 8, 58⟩,
  ⟨598, 530, 6, 8, 62⟩,
  ⟨598, 532, 6, 8, 64⟩,
  ⟨598, 576, 6, 8, 58⟩,
  ⟨598, 578, 4, 8, 62⟩,
  ⟨598, 580, 6, 8, 64⟩,
  ⟨598, 592, 6, 8, 66⟩,
  ⟨598, 594, 6, 8, 58⟩,
  ⟨598, 596, 6, 8, 60⟩]

theorem erdos1011PriceS10A4L9Range597Keys : erdos1011PriceS10A4L9Range597Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range597Domain 597 2 := by decide +kernel

theorem erdos1011PriceS10A4L9Range597Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range597Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range597 {R J : Nat}
    (hR : 597 ≤ R ∧ R < 599) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range597Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range597Keys erdos1011PriceS10A4L9Range597Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range597
