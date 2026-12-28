import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range873Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range873Table : List Erdos1011PriceWitness := [
  ⟨873, 1, 8, 6, 48⟩,
  ⟨873, 8, 8, 4, 46⟩,
  ⟨873, 9, 6, 6, 74⟩,
  ⟨873, 32, 8, 6, 46⟩,
  ⟨873, 33, 6, 6, 76⟩,
  ⟨873, 40, 6, 6, 76⟩,
  ⟨873, 41, 6, 8, 90⟩,
  ⟨873, 64, 6, 8, 48⟩,
  ⟨873, 72, 6, 8, 74⟩,
  ⟨873, 256, 6, 8, 48⟩,
  ⟨873, 257, 6, 8, 72⟩,
  ⟨873, 264, 6, 8, 74⟩,
  ⟨873, 265, 6, 8, 86⟩,
  ⟨873, 288, 6, 8, 74⟩,
  ⟨873, 289, 6, 8, 86⟩,
  ⟨873, 296, 6, 8, 88⟩,
  ⟨873, 297, 6, 8, 88⟩,
  ⟨873, 320, 6, 8, 70⟩,
  ⟨873, 328, 6, 8, 84⟩,
  ⟨873, 512, 6, 8, 48⟩,
  ⟨873, 513, 6, 8, 72⟩,
  ⟨873, 520, 6, 8, 74⟩,
  ⟨873, 521, 6, 8, 86⟩,
  ⟨873, 544, 6, 8, 74⟩,
  ⟨873, 545, 6, 8, 86⟩,
  ⟨873, 552, 6, 8, 88⟩,
  ⟨873, 553, 6, 8, 88⟩,
  ⟨873, 576, 6, 8, 70⟩,
  ⟨873, 584, 6, 8, 84⟩,
  ⟨873, 768, 6, 8, 70⟩,
  ⟨873, 769, 6, 8, 82⟩,
  ⟨873, 776, 6, 8, 84⟩,
  ⟨873, 777, 6, 8, 84⟩,
  ⟨873, 800, 6, 8, 84⟩,
  ⟨873, 801, 4, 8, 84⟩,
  ⟨873, 808, 6, 8, 86⟩,
  ⟨873, 832, 4, 8, 76⟩,
  ⟨873, 840, 4, 8, 78⟩]

theorem erdos1011PriceS10A4L7Range873Keys : erdos1011PriceS10A4L7Range873Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range873Domain 873 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range873Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range873Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range873 {R J : Nat}
    (hR : 873 ≤ R ∧ R < 874) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range873Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range873Keys erdos1011PriceS10A4L7Range873Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range873
