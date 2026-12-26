import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range895J1Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (580 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range895J1Table : List Erdos1011PriceWitness := [
  ⟨895, 580, 3, 6, 80⟩,
  ⟨895, 584, 3, 6, 80⟩,
  ⟨895, 586, 3, 8, 97⟩,
  ⟨895, 592, 3, 6, 80⟩,
  ⟨895, 594, 3, 8, 97⟩,
  ⟨895, 596, 3, 8, 97⟩,
  ⟨895, 768, 3, 5, 60⟩,
  ⟨895, 769, 3, 6, 80⟩,
  ⟨895, 770, 3, 6, 80⟩,
  ⟨895, 772, 3, 6, 80⟩,
  ⟨895, 773, 3, 8, 97⟩,
  ⟨895, 776, 3, 6, 80⟩,
  ⟨895, 777, 3, 8, 97⟩,
  ⟨895, 778, 3, 8, 97⟩,
  ⟨895, 784, 3, 6, 80⟩,
  ⟨895, 785, 3, 8, 97⟩,
  ⟨895, 786, 3, 8, 97⟩,
  ⟨895, 788, 3, 8, 97⟩,
  ⟨895, 800, 3, 6, 80⟩,
  ⟨895, 801, 3, 8, 97⟩,
  ⟨895, 802, 3, 8, 97⟩,
  ⟨895, 804, 3, 8, 97⟩,
  ⟨895, 808, 3, 8, 97⟩,
  ⟨895, 832, 3, 6, 80⟩,
  ⟨895, 834, 3, 8, 97⟩,
  ⟨895, 836, 3, 8, 97⟩,
  ⟨895, 840, 3, 8, 97⟩,
  ⟨895, 848, 3, 8, 97⟩]

theorem erdos1011PriceS10A4L7Range895J1Keys : erdos1011PriceS10A4L7Range895J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range895J1Domain 895 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range895J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range895J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range895J1 {R J : Nat}
    (hR : 895 ≤ R ∧ R < 896) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hJrange : 580 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L7Range895J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range895J1Keys erdos1011PriceS10A4L7Range895J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range895J1
