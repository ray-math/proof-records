import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range638Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range638Table : List Erdos1011PriceWitness := [
  ⟨638, 2, 4, 4, 38⟩,
  ⟨638, 4, 4, 4, 38⟩,
  ⟨638, 8, 4, 4, 38⟩,
  ⟨638, 10, 4, 6, 60⟩,
  ⟨638, 16, 4, 4, 38⟩,
  ⟨638, 18, 4, 6, 60⟩,
  ⟨638, 20, 4, 6, 60⟩,
  ⟨638, 32, 4, 4, 38⟩,
  ⟨638, 34, 4, 6, 60⟩,
  ⟨638, 36, 4, 6, 60⟩,
  ⟨638, 40, 4, 6, 60⟩,
  ⟨638, 42, 4, 6, 78⟩,
  ⟨638, 64, 4, 4, 38⟩,
  ⟨638, 66, 4, 4, 60⟩,
  ⟨638, 68, 4, 6, 60⟩,
  ⟨638, 72, 4, 6, 60⟩,
  ⟨638, 74, 4, 6, 76⟩,
  ⟨638, 80, 4, 6, 60⟩,
  ⟨638, 82, 4, 6, 76⟩,
  ⟨638, 84, 4, 6, 78⟩,
  ⟨638, 512, 4, 4, 38⟩,
  ⟨638, 514, 4, 6, 60⟩,
  ⟨638, 516, 4, 6, 60⟩,
  ⟨638, 520, 4, 6, 60⟩,
  ⟨638, 522, 4, 6, 78⟩,
  ⟨638, 528, 4, 6, 60⟩,
  ⟨638, 530, 4, 6, 78⟩,
  ⟨638, 532, 4, 8, 76⟩,
  ⟨638, 544, 4, 6, 60⟩,
  ⟨638, 546, 4, 6, 78⟩,
  ⟨638, 548, 3, 8, 76⟩,
  ⟨638, 552, 4, 8, 76⟩,
  ⟨638, 554, 3, 8, 84⟩,
  ⟨638, 576, 4, 6, 60⟩,
  ⟨638, 578, 4, 6, 76⟩,
  ⟨638, 580, 4, 6, 78⟩,
  ⟨638, 584, 4, 6, 78⟩,
  ⟨638, 586, 4, 8, 86⟩,
  ⟨638, 592, 4, 6, 78⟩,
  ⟨638, 594, 4, 8, 86⟩,
  ⟨638, 596, 3, 8, 84⟩]

theorem erdos1011PriceS10A4L9Range638Keys : erdos1011PriceS10A4L9Range638Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range638Domain 638 1 := by decide +kernel

theorem erdos1011PriceS10A4L9Range638Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range638Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range638 {R J : Nat}
    (hR : 638 ≤ R ∧ R < 639) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range638Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range638Keys erdos1011PriceS10A4L9Range638Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range638
