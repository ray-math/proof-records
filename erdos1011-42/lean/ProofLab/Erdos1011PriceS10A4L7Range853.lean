import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range853Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range853Table : List Erdos1011PriceWitness := [
  ⟨853, 1, 8, 6, 48⟩,
  ⟨853, 4, 8, 4, 46⟩,
  ⟨853, 5, 8, 6, 80⟩,
  ⟨853, 16, 8, 4, 46⟩,
  ⟨853, 17, 8, 6, 78⟩,
  ⟨853, 20, 8, 6, 76⟩,
  ⟨853, 21, 6, 6, 96⟩,
  ⟨853, 64, 8, 6, 48⟩,
  ⟨853, 68, 8, 6, 78⟩,
  ⟨853, 80, 8, 6, 80⟩,
  ⟨853, 84, 6, 6, 96⟩,
  ⟨853, 256, 8, 8, 48⟩,
  ⟨853, 257, 6, 8, 74⟩,
  ⟨853, 260, 6, 8, 76⟩,
  ⟨853, 261, 6, 8, 88⟩,
  ⟨853, 272, 6, 8, 76⟩,
  ⟨853, 273, 6, 8, 88⟩,
  ⟨853, 276, 6, 8, 90⟩,
  ⟨853, 277, 6, 8, 90⟩,
  ⟨853, 320, 6, 8, 74⟩,
  ⟨853, 324, 6, 8, 88⟩,
  ⟨853, 336, 6, 8, 88⟩,
  ⟨853, 340, 6, 8, 90⟩,
  ⟨853, 512, 8, 8, 48⟩,
  ⟨853, 513, 6, 8, 74⟩,
  ⟨853, 516, 6, 8, 76⟩,
  ⟨853, 517, 6, 8, 88⟩,
  ⟨853, 528, 6, 8, 76⟩,
  ⟨853, 529, 6, 8, 88⟩,
  ⟨853, 532, 6, 8, 90⟩,
  ⟨853, 533, 6, 8, 90⟩,
  ⟨853, 576, 6, 8, 74⟩,
  ⟨853, 580, 6, 8, 88⟩,
  ⟨853, 592, 6, 8, 88⟩,
  ⟨853, 596, 6, 8, 90⟩,
  ⟨853, 768, 6, 8, 68⟩,
  ⟨853, 769, 4, 8, 74⟩,
  ⟨853, 772, 4, 8, 82⟩,
  ⟨853, 773, 4, 8, 76⟩,
  ⟨853, 784, 4, 8, 82⟩,
  ⟨853, 785, 4, 8, 76⟩,
  ⟨853, 788, 4, 8, 84⟩,
  ⟨853, 832, 4, 8, 74⟩,
  ⟨853, 836, 4, 8, 76⟩,
  ⟨853, 848, 4, 8, 76⟩]

theorem erdos1011PriceS10A4L7Range853Keys : erdos1011PriceS10A4L7Range853Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range853Domain 853 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range853Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range853Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range853 {R J : Nat}
    (hR : 853 ≤ R ∧ R < 854) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range853Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range853Keys erdos1011PriceS10A4L7Range853Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range853
