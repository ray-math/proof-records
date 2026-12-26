import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range969Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range969Table : List Erdos1011PriceWitness := [
  ⟨969, 1, 8, 4, 46⟩,
  ⟨969, 8, 8, 4, 46⟩,
  ⟨969, 9, 6, 6, 76⟩,
  ⟨969, 64, 8, 8, 48⟩,
  ⟨969, 65, 6, 8, 76⟩,
  ⟨969, 72, 6, 8, 76⟩,
  ⟨969, 73, 6, 8, 90⟩,
  ⟨969, 128, 8, 8, 48⟩,
  ⟨969, 129, 6, 8, 76⟩,
  ⟨969, 136, 6, 8, 76⟩,
  ⟨969, 137, 6, 8, 90⟩,
  ⟨969, 192, 6, 8, 72⟩,
  ⟨969, 193, 6, 8, 86⟩,
  ⟨969, 200, 6, 8, 86⟩,
  ⟨969, 201, 6, 8, 88⟩,
  ⟨969, 256, 8, 8, 48⟩,
  ⟨969, 257, 6, 8, 76⟩,
  ⟨969, 264, 6, 8, 76⟩,
  ⟨969, 265, 6, 8, 90⟩,
  ⟨969, 320, 6, 8, 72⟩,
  ⟨969, 321, 6, 8, 86⟩,
  ⟨969, 328, 6, 8, 86⟩,
  ⟨969, 329, 6, 8, 88⟩,
  ⟨969, 384, 6, 8, 72⟩,
  ⟨969, 385, 6, 8, 86⟩,
  ⟨969, 392, 6, 8, 86⟩,
  ⟨969, 393, 6, 8, 88⟩,
  ⟨969, 448, 4, 8, 82⟩,
  ⟨969, 449, 4, 8, 84⟩,
  ⟨969, 456, 4, 8, 84⟩,
  ⟨969, 512, 8, 8, 48⟩,
  ⟨969, 513, 6, 8, 76⟩,
  ⟨969, 520, 6, 8, 76⟩,
  ⟨969, 521, 6, 8, 90⟩,
  ⟨969, 576, 6, 8, 72⟩,
  ⟨969, 577, 6, 8, 86⟩,
  ⟨969, 584, 6, 8, 86⟩,
  ⟨969, 585, 6, 8, 88⟩,
  ⟨969, 640, 6, 8, 72⟩,
  ⟨969, 641, 6, 8, 86⟩,
  ⟨969, 648, 6, 8, 86⟩,
  ⟨969, 649, 6, 8, 88⟩,
  ⟨969, 704, 4, 8, 82⟩,
  ⟨969, 705, 4, 8, 84⟩,
  ⟨969, 712, 4, 8, 84⟩,
  ⟨969, 768, 6, 8, 72⟩,
  ⟨969, 769, 6, 8, 86⟩,
  ⟨969, 776, 6, 8, 86⟩,
  ⟨969, 777, 6, 8, 88⟩,
  ⟨969, 832, 4, 8, 82⟩,
  ⟨969, 833, 4, 8, 84⟩,
  ⟨969, 840, 4, 8, 84⟩,
  ⟨969, 896, 4, 8, 82⟩,
  ⟨969, 897, 4, 8, 84⟩,
  ⟨969, 904, 4, 8, 84⟩,
  ⟨969, 960, 2, 8, 66⟩]

theorem erdos1011PriceS10A4L5Range969Keys : erdos1011PriceS10A4L5Range969Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range969Domain 969 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range969Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range969Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range969 {R J : Nat}
    (hR : 969 ≤ R ∧ R < 970) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range969Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range969Keys erdos1011PriceS10A4L5Range969Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range969
