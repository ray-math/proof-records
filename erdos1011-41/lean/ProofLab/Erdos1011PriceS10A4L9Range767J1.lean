import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range767J1Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (584 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range767J1Table : List Erdos1011PriceWitness := [
  ⟨767, 584, 2, 6, 72⟩,
  ⟨767, 585, 2, 6, 84⟩,
  ⟨767, 586, 2, 8, 82⟩,
  ⟨767, 592, 2, 6, 74⟩,
  ⟨767, 593, 2, 6, 86⟩,
  ⟨767, 594, 2, 8, 82⟩,
  ⟨767, 596, 2, 8, 86⟩,
  ⟨767, 640, 3, 3, 56⟩,
  ⟨767, 641, 3, 5, 76⟩,
  ⟨767, 642, 3, 5, 76⟩,
  ⟨767, 644, 3, 5, 76⟩,
  ⟨767, 645, 3, 6, 91⟩,
  ⟨767, 648, 3, 5, 76⟩,
  ⟨767, 649, 3, 6, 91⟩,
  ⟨767, 650, 2, 6, 86⟩,
  ⟨767, 656, 3, 5, 76⟩,
  ⟨767, 657, 3, 6, 91⟩,
  ⟨767, 658, 2, 6, 84⟩,
  ⟨767, 660, 2, 6, 90⟩,
  ⟨767, 672, 3, 5, 76⟩,
  ⟨767, 673, 3, 6, 91⟩,
  ⟨767, 674, 2, 6, 86⟩,
  ⟨767, 676, 2, 6, 90⟩,
  ⟨767, 680, 2, 6, 90⟩]

theorem erdos1011PriceS10A4L9Range767J1Keys : erdos1011PriceS10A4L9Range767J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range767J1Domain 767 1 := by decide +kernel

theorem erdos1011PriceS10A4L9Range767J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range767J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range767J1 {R J : Nat}
    (hR : 767 ≤ R ∧ R < 768) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hJrange : 584 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L9Range767J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range767J1Keys erdos1011PriceS10A4L9Range767J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range767J1
