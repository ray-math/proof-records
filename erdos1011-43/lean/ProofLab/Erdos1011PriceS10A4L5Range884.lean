import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range884Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range884Table : List Erdos1011PriceWitness := [
  ⟨884, 4, 8, 4, 46⟩,
  ⟨884, 16, 8, 4, 46⟩,
  ⟨884, 20, 6, 6, 76⟩,
  ⟨884, 32, 8, 8, 48⟩,
  ⟨884, 36, 6, 8, 76⟩,
  ⟨884, 48, 6, 8, 76⟩,
  ⟨884, 52, 6, 8, 90⟩,
  ⟨884, 64, 8, 8, 48⟩,
  ⟨884, 68, 6, 8, 76⟩,
  ⟨884, 80, 6, 8, 76⟩,
  ⟨884, 84, 6, 8, 90⟩,
  ⟨884, 96, 6, 8, 72⟩,
  ⟨884, 100, 6, 8, 86⟩,
  ⟨884, 112, 6, 8, 86⟩,
  ⟨884, 116, 6, 8, 88⟩,
  ⟨884, 256, 8, 8, 48⟩,
  ⟨884, 260, 6, 8, 76⟩,
  ⟨884, 272, 6, 8, 76⟩,
  ⟨884, 276, 6, 8, 90⟩,
  ⟨884, 288, 6, 8, 72⟩,
  ⟨884, 292, 6, 8, 86⟩,
  ⟨884, 304, 6, 8, 86⟩,
  ⟨884, 308, 6, 8, 88⟩,
  ⟨884, 320, 6, 8, 72⟩,
  ⟨884, 324, 6, 8, 86⟩,
  ⟨884, 336, 6, 8, 86⟩,
  ⟨884, 340, 6, 8, 88⟩,
  ⟨884, 352, 4, 8, 82⟩,
  ⟨884, 356, 4, 8, 84⟩,
  ⟨884, 368, 4, 8, 84⟩,
  ⟨884, 512, 8, 8, 48⟩,
  ⟨884, 516, 6, 8, 76⟩,
  ⟨884, 528, 6, 8, 76⟩,
  ⟨884, 532, 6, 8, 90⟩,
  ⟨884, 544, 6, 8, 72⟩,
  ⟨884, 548, 6, 8, 86⟩,
  ⟨884, 560, 6, 8, 86⟩,
  ⟨884, 564, 6, 8, 88⟩,
  ⟨884, 576, 6, 8, 72⟩,
  ⟨884, 580, 6, 8, 86⟩,
  ⟨884, 592, 6, 8, 86⟩,
  ⟨884, 596, 6, 8, 88⟩,
  ⟨884, 608, 4, 8, 82⟩,
  ⟨884, 612, 4, 8, 84⟩,
  ⟨884, 624, 4, 8, 84⟩,
  ⟨884, 768, 6, 8, 72⟩,
  ⟨884, 772, 6, 8, 86⟩,
  ⟨884, 784, 6, 8, 86⟩,
  ⟨884, 788, 6, 8, 88⟩,
  ⟨884, 800, 4, 8, 82⟩,
  ⟨884, 804, 4, 8, 84⟩,
  ⟨884, 816, 4, 8, 84⟩,
  ⟨884, 832, 4, 8, 82⟩,
  ⟨884, 836, 4, 8, 84⟩,
  ⟨884, 848, 4, 8, 84⟩,
  ⟨884, 864, 2, 8, 66⟩]

theorem erdos1011PriceS10A4L5Range884Keys : erdos1011PriceS10A4L5Range884Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range884Domain 884 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range884Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range884Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range884 {R J : Nat}
    (hR : 884 ≤ R ∧ R < 885) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range884Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range884Keys erdos1011PriceS10A4L5Range884Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range884
