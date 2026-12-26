import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range767J1Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (580 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range767J1Table : List Erdos1011PriceWitness := [
  ⟨767, 580, 3, 6, 80⟩,
  ⟨767, 584, 3, 6, 80⟩,
  ⟨767, 586, 3, 8, 97⟩,
  ⟨767, 592, 3, 6, 80⟩,
  ⟨767, 594, 3, 8, 97⟩,
  ⟨767, 596, 3, 8, 97⟩,
  ⟨767, 640, 3, 5, 60⟩,
  ⟨767, 641, 3, 6, 80⟩,
  ⟨767, 642, 3, 6, 80⟩,
  ⟨767, 644, 3, 6, 80⟩,
  ⟨767, 645, 3, 8, 97⟩,
  ⟨767, 648, 3, 6, 80⟩,
  ⟨767, 649, 3, 8, 97⟩,
  ⟨767, 650, 3, 8, 97⟩,
  ⟨767, 656, 3, 6, 80⟩,
  ⟨767, 657, 3, 8, 97⟩,
  ⟨767, 658, 3, 8, 97⟩,
  ⟨767, 660, 3, 8, 97⟩,
  ⟨767, 672, 3, 6, 80⟩,
  ⟨767, 673, 3, 8, 97⟩,
  ⟨767, 674, 3, 8, 97⟩,
  ⟨767, 676, 3, 8, 97⟩,
  ⟨767, 680, 3, 8, 97⟩,
  ⟨767, 704, 3, 6, 80⟩,
  ⟨767, 706, 3, 8, 97⟩,
  ⟨767, 708, 3, 8, 97⟩,
  ⟨767, 712, 3, 8, 97⟩,
  ⟨767, 720, 3, 8, 97⟩]

theorem erdos1011PriceS10A4L7Range767J1Keys : erdos1011PriceS10A4L7Range767J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range767J1Domain 767 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range767J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range767J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range767J1 {R J : Nat}
    (hR : 767 ≤ R ∧ R < 768) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hJrange : 580 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L7Range767J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range767J1Keys erdos1011PriceS10A4L7Range767J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range767J1
