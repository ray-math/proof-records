import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range626Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range626Table : List Erdos1011PriceWitness := [
  ⟨626, 2, 8, 6, 38⟩,
  ⟨626, 16, 6, 6, 40⟩,
  ⟨626, 18, 6, 6, 58⟩,
  ⟨626, 32, 6, 8, 38⟩,
  ⟨626, 34, 6, 8, 58⟩,
  ⟨626, 64, 8, 6, 38⟩,
  ⟨626, 66, 6, 6, 60⟩,
  ⟨626, 80, 6, 8, 60⟩,
  ⟨626, 82, 6, 8, 68⟩,
  ⟨626, 512, 6, 8, 38⟩,
  ⟨626, 514, 6, 8, 58⟩,
  ⟨626, 528, 6, 8, 58⟩,
  ⟨626, 530, 6, 8, 66⟩,
  ⟨626, 544, 6, 8, 58⟩,
  ⟨626, 546, 6, 10, 68⟩,
  ⟨626, 576, 6, 8, 58⟩,
  ⟨626, 578, 6, 8, 68⟩,
  ⟨626, 592, 6, 8, 70⟩,
  ⟨626, 594, 6, 10, 68⟩,
  ⟨627, 1, 6, 6, 36⟩,
  ⟨627, 2, 6, 6, 36⟩,
  ⟨627, 16, 6, 6, 36⟩,
  ⟨627, 17, 6, 6, 62⟩,
  ⟨627, 18, 6, 6, 60⟩,
  ⟨627, 32, 6, 6, 36⟩,
  ⟨627, 33, 6, 6, 64⟩,
  ⟨627, 34, 6, 6, 64⟩,
  ⟨627, 64, 6, 6, 36⟩,
  ⟨627, 65, 6, 6, 60⟩,
  ⟨627, 66, 6, 6, 62⟩,
  ⟨627, 80, 6, 6, 62⟩,
  ⟨627, 81, 6, 6, 78⟩,
  ⟨627, 82, 6, 6, 78⟩,
  ⟨627, 512, 6, 6, 36⟩,
  ⟨627, 513, 6, 6, 64⟩,
  ⟨627, 514, 6, 6, 64⟩,
  ⟨627, 528, 6, 6, 64⟩,
  ⟨627, 529, 4, 8, 78⟩,
  ⟨627, 530, 4, 8, 76⟩,
  ⟨627, 544, 4, 8, 64⟩,
  ⟨627, 545, 4, 8, 76⟩,
  ⟨627, 546, 4, 8, 76⟩,
  ⟨627, 576, 6, 6, 64⟩,
  ⟨627, 577, 4, 8, 76⟩,
  ⟨627, 578, 4, 8, 78⟩,
  ⟨627, 592, 4, 8, 78⟩,
  ⟨627, 593, 4, 8, 82⟩,
  ⟨627, 594, 4, 8, 82⟩,
  ⟨628, 4, 8, 4, 38⟩,
  ⟨628, 16, 8, 6, 38⟩,
  ⟨628, 20, 8, 6, 62⟩,
  ⟨628, 32, 6, 8, 40⟩,
  ⟨628, 36, 6, 8, 60⟩,
  ⟨628, 64, 8, 6, 40⟩,
  ⟨628, 68, 6, 6, 62⟩,
  ⟨628, 80, 6, 6, 64⟩,
  ⟨628, 84, 6, 8, 72⟩,
  ⟨628, 512, 6, 8, 40⟩,
  ⟨628, 516, 6, 8, 60⟩,
  ⟨628, 528, 6, 8, 60⟩,
  ⟨628, 532, 6, 8, 70⟩,
  ⟨628, 544, 6, 10, 58⟩,
  ⟨628, 548, 6, 10, 68⟩,
  ⟨628, 576, 6, 8, 60⟩,
  ⟨628, 580, 6, 8, 68⟩,
  ⟨628, 592, 6, 8, 70⟩,
  ⟨628, 596, 6, 10, 70⟩]

theorem erdos1011PriceS10A5L9Range626Keys : erdos1011PriceS10A5L9Range626Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range626Domain 626 3 := by decide +kernel

theorem erdos1011PriceS10A5L9Range626Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range626Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range626 {R J : Nat}
    (hR : 626 ≤ R ∧ R < 629) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range626Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range626Keys erdos1011PriceS10A5L9Range626Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range626
