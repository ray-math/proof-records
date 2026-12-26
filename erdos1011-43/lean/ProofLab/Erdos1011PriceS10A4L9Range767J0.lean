import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range767J0Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 584))
def erdos1011PriceS10A4L9Range767J0Table : List Erdos1011PriceWitness := [
  ⟨767, 1, 3, 1, 33⟩,
  ⟨767, 2, 3, 3, 34⟩,
  ⟨767, 4, 3, 3, 34⟩,
  ⟨767, 5, 3, 3, 56⟩,
  ⟨767, 8, 3, 3, 34⟩,
  ⟨767, 9, 3, 3, 56⟩,
  ⟨767, 10, 3, 5, 58⟩,
  ⟨767, 16, 3, 3, 34⟩,
  ⟨767, 17, 3, 3, 56⟩,
  ⟨767, 18, 3, 5, 58⟩,
  ⟨767, 20, 3, 5, 58⟩,
  ⟨767, 21, 3, 5, 76⟩,
  ⟨767, 32, 3, 3, 34⟩,
  ⟨767, 33, 3, 3, 56⟩,
  ⟨767, 34, 3, 5, 58⟩,
  ⟨767, 36, 3, 4, 58⟩,
  ⟨767, 37, 3, 5, 76⟩,
  ⟨767, 40, 3, 5, 58⟩,
  ⟨767, 41, 3, 5, 76⟩,
  ⟨767, 42, 3, 6, 78⟩,
  ⟨767, 64, 3, 3, 34⟩,
  ⟨767, 65, 3, 3, 56⟩,
  ⟨767, 66, 3, 5, 58⟩,
  ⟨767, 68, 3, 5, 58⟩,
  ⟨767, 69, 3, 5, 76⟩,
  ⟨767, 72, 3, 5, 58⟩,
  ⟨767, 73, 3, 5, 76⟩,
  ⟨767, 74, 2, 6, 78⟩,
  ⟨767, 80, 3, 5, 58⟩,
  ⟨767, 81, 3, 5, 76⟩,
  ⟨767, 82, 2, 6, 78⟩,
  ⟨767, 84, 3, 6, 78⟩,
  ⟨767, 85, 3, 6, 92⟩,
  ⟨767, 128, 3, 1, 33⟩,
  ⟨767, 129, 3, 3, 56⟩,
  ⟨767, 130, 3, 3, 56⟩,
  ⟨767, 132, 3, 3, 56⟩,
  ⟨767, 133, 3, 5, 76⟩,
  ⟨767, 136, 3, 3, 56⟩,
  ⟨767, 137, 3, 4, 76⟩,
  ⟨767, 138, 3, 5, 76⟩,
  ⟨767, 144, 3, 3, 56⟩,
  ⟨767, 145, 3, 4, 76⟩,
  ⟨767, 146, 3, 5, 76⟩,
  ⟨767, 148, 3, 5, 76⟩,
  ⟨767, 149, 3, 6, 91⟩,
  ⟨767, 160, 3, 3, 56⟩,
  ⟨767, 161, 3, 5, 76⟩,
  ⟨767, 162, 3, 5, 76⟩,
  ⟨767, 164, 3, 5, 76⟩,
  ⟨767, 165, 3, 6, 91⟩,
  ⟨767, 168, 3, 5, 76⟩,
  ⟨767, 169, 3, 6, 91⟩,
  ⟨767, 170, 3, 6, 92⟩,
  ⟨767, 512, 3, 3, 34⟩,
  ⟨767, 513, 3, 3, 56⟩,
  ⟨767, 514, 3, 5, 58⟩,
  ⟨767, 516, 3, 5, 58⟩,
  ⟨767, 517, 3, 5, 76⟩,
  ⟨767, 520, 3, 5, 58⟩,
  ⟨767, 521, 3, 5, 76⟩,
  ⟨767, 522, 2, 6, 74⟩,
  ⟨767, 528, 3, 5, 58⟩,
  ⟨767, 529, 3, 5, 76⟩,
  ⟨767, 530, 2, 6, 72⟩,
  ⟨767, 532, 2, 6, 78⟩,
  ⟨767, 533, 2, 6, 90⟩,
  ⟨767, 544, 3, 5, 58⟩,
  ⟨767, 545, 3, 5, 76⟩,
  ⟨767, 546, 2, 6, 74⟩,
  ⟨767, 548, 2, 6, 78⟩,
  ⟨767, 549, 2, 6, 90⟩,
  ⟨767, 552, 2, 6, 78⟩,
  ⟨767, 553, 2, 6, 90⟩,
  ⟨767, 554, 2, 8, 86⟩,
  ⟨767, 576, 3, 5, 58⟩,
  ⟨767, 577, 3, 5, 76⟩,
  ⟨767, 578, 2, 6, 70⟩,
  ⟨767, 580, 2, 6, 74⟩,
  ⟨767, 581, 2, 6, 86⟩]

theorem erdos1011PriceS10A4L9Range767J0Keys : erdos1011PriceS10A4L9Range767J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range767J0Domain 767 1 := by decide +kernel

theorem erdos1011PriceS10A4L9Range767J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range767J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range767J0 {R J : Nat}
    (hR : 767 ≤ R ∧ R < 768) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hJrange : 0 ≤ J ∧ J < 584)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L9Range767J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range767J0Keys erdos1011PriceS10A4L9Range767J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range767J0
