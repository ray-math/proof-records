import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range853Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range853Table : List Erdos1011PriceWitness := [
  ⟨853, 1, 8, 6, 48⟩,
  ⟨853, 4, 8, 4, 46⟩,
  ⟨853, 5, 8, 6, 80⟩,
  ⟨853, 16, 8, 6, 48⟩,
  ⟨853, 20, 8, 6, 80⟩,
  ⟨853, 64, 8, 8, 48⟩,
  ⟨853, 65, 8, 8, 80⟩,
  ⟨853, 68, 8, 8, 80⟩,
  ⟨853, 69, 6, 8, 96⟩,
  ⟨853, 80, 8, 8, 80⟩,
  ⟨853, 84, 6, 8, 96⟩,
  ⟨853, 256, 8, 8, 48⟩,
  ⟨853, 257, 8, 8, 80⟩,
  ⟨853, 260, 8, 8, 80⟩,
  ⟨853, 261, 6, 8, 96⟩,
  ⟨853, 272, 8, 8, 80⟩,
  ⟨853, 276, 6, 8, 96⟩,
  ⟨853, 320, 6, 8, 76⟩,
  ⟨853, 321, 6, 8, 88⟩,
  ⟨853, 324, 6, 8, 90⟩,
  ⟨853, 325, 6, 8, 90⟩,
  ⟨853, 336, 6, 8, 88⟩,
  ⟨853, 340, 6, 8, 90⟩,
  ⟨853, 512, 8, 8, 48⟩,
  ⟨853, 513, 8, 8, 80⟩,
  ⟨853, 516, 8, 8, 80⟩,
  ⟨853, 517, 6, 8, 96⟩,
  ⟨853, 528, 8, 8, 80⟩,
  ⟨853, 532, 6, 8, 96⟩,
  ⟨853, 576, 6, 8, 76⟩,
  ⟨853, 577, 6, 8, 88⟩,
  ⟨853, 580, 6, 8, 90⟩,
  ⟨853, 581, 6, 8, 90⟩,
  ⟨853, 592, 6, 8, 88⟩,
  ⟨853, 596, 6, 8, 90⟩,
  ⟨853, 768, 6, 8, 76⟩,
  ⟨853, 769, 6, 8, 88⟩,
  ⟨853, 772, 6, 8, 90⟩,
  ⟨853, 773, 6, 8, 90⟩,
  ⟨853, 784, 6, 8, 88⟩,
  ⟨853, 788, 6, 8, 90⟩,
  ⟨853, 832, 4, 8, 82⟩,
  ⟨853, 833, 4, 8, 76⟩,
  ⟨853, 836, 4, 8, 84⟩,
  ⟨853, 848, 4, 8, 76⟩]

theorem erdos1011PriceS10A4L5Range853Keys : erdos1011PriceS10A4L5Range853Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range853Domain 853 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range853Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range853Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range853 {R J : Nat}
    (hR : 853 ≤ R ∧ R < 854) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range853Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range853Keys erdos1011PriceS10A4L5Range853Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range853
