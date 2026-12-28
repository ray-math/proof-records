import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range886Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range886Table : List Erdos1011PriceWitness := [
  ⟨886, 2, 6, 4, 46⟩,
  ⟨886, 4, 6, 4, 46⟩,
  ⟨886, 16, 6, 4, 46⟩,
  ⟨886, 18, 4, 6, 76⟩,
  ⟨886, 20, 4, 6, 78⟩,
  ⟨886, 32, 6, 6, 46⟩,
  ⟨886, 34, 4, 6, 72⟩,
  ⟨886, 36, 4, 6, 72⟩,
  ⟨886, 64, 6, 4, 46⟩,
  ⟨886, 66, 4, 6, 76⟩,
  ⟨886, 68, 4, 6, 76⟩,
  ⟨886, 80, 4, 6, 76⟩,
  ⟨886, 82, 4, 6, 88⟩,
  ⟨886, 84, 4, 6, 92⟩,
  ⟨886, 256, 6, 2, 44⟩,
  ⟨886, 258, 6, 4, 76⟩,
  ⟨886, 260, 6, 4, 74⟩,
  ⟨886, 272, 6, 4, 74⟩,
  ⟨886, 274, 4, 6, 90⟩,
  ⟨886, 276, 4, 6, 92⟩,
  ⟨886, 288, 4, 6, 72⟩,
  ⟨886, 290, 4, 6, 88⟩,
  ⟨886, 292, 4, 6, 86⟩,
  ⟨886, 320, 6, 4, 76⟩,
  ⟨886, 322, 4, 6, 92⟩,
  ⟨886, 324, 4, 6, 90⟩,
  ⟨886, 336, 4, 6, 90⟩,
  ⟨886, 338, 4, 6, 98⟩,
  ⟨886, 340, 4, 6, 100⟩,
  ⟨886, 512, 6, 6, 46⟩,
  ⟨886, 514, 4, 6, 72⟩,
  ⟨886, 516, 4, 6, 72⟩,
  ⟨886, 528, 4, 6, 72⟩,
  ⟨886, 530, 4, 8, 86⟩,
  ⟨886, 532, 4, 8, 86⟩,
  ⟨886, 544, 4, 8, 64⟩,
  ⟨886, 546, 3, 8, 78⟩,
  ⟨886, 548, 3, 8, 76⟩,
  ⟨886, 576, 4, 6, 72⟩,
  ⟨886, 578, 4, 8, 86⟩,
  ⟨886, 580, 4, 8, 86⟩,
  ⟨886, 592, 4, 8, 86⟩,
  ⟨886, 594, 4, 8, 92⟩,
  ⟨886, 596, 4, 8, 92⟩,
  ⟨886, 768, 4, 6, 72⟩,
  ⟨886, 770, 4, 6, 88⟩,
  ⟨886, 772, 4, 6, 86⟩,
  ⟨886, 784, 4, 6, 86⟩,
  ⟨886, 786, 4, 8, 94⟩,
  ⟨886, 788, 4, 8, 94⟩,
  ⟨886, 800, 4, 8, 80⟩,
  ⟨886, 802, 3, 8, 85⟩,
  ⟨886, 804, 3, 8, 83⟩,
  ⟨886, 832, 4, 6, 88⟩,
  ⟨886, 834, 4, 8, 94⟩,
  ⟨886, 836, 4, 8, 94⟩,
  ⟨886, 848, 4, 8, 94⟩]

theorem erdos1011PriceS10A4L9Range886Keys : erdos1011PriceS10A4L9Range886Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range886Domain 886 1 := by decide +kernel

theorem erdos1011PriceS10A4L9Range886Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range886Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range886 {R J : Nat}
    (hR : 886 ≤ R ∧ R < 887) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range886Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range886Keys erdos1011PriceS10A4L9Range886Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range886
