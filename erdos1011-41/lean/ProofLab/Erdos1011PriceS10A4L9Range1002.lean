import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range1002Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range1002Table : List Erdos1011PriceWitness := [
  ⟨1002, 2, 6, 2, 46⟩,
  ⟨1002, 8, 6, 2, 46⟩,
  ⟨1002, 10, 6, 4, 74⟩,
  ⟨1002, 32, 6, 4, 48⟩,
  ⟨1002, 34, 6, 4, 76⟩,
  ⟨1002, 40, 6, 4, 78⟩,
  ⟨1002, 42, 6, 4, 96⟩,
  ⟨1002, 64, 6, 6, 48⟩,
  ⟨1002, 66, 4, 6, 78⟩,
  ⟨1002, 72, 4, 6, 78⟩,
  ⟨1002, 74, 4, 6, 92⟩,
  ⟨1002, 128, 6, 6, 48⟩,
  ⟨1002, 130, 4, 6, 78⟩,
  ⟨1002, 136, 4, 6, 78⟩,
  ⟨1002, 138, 4, 6, 92⟩,
  ⟨1002, 160, 4, 6, 78⟩,
  ⟨1002, 162, 4, 6, 92⟩,
  ⟨1002, 168, 4, 6, 94⟩,
  ⟨1002, 170, 4, 6, 102⟩,
  ⟨1002, 256, 6, 4, 48⟩,
  ⟨1002, 258, 6, 4, 78⟩,
  ⟨1002, 264, 6, 4, 76⟩,
  ⟨1002, 266, 6, 4, 96⟩,
  ⟨1002, 288, 6, 6, 78⟩,
  ⟨1002, 290, 4, 6, 96⟩,
  ⟨1002, 296, 4, 6, 96⟩,
  ⟨1002, 298, 4, 6, 104⟩,
  ⟨1002, 320, 4, 6, 78⟩,
  ⟨1002, 322, 4, 6, 94⟩,
  ⟨1002, 328, 4, 6, 92⟩,
  ⟨1002, 330, 4, 6, 102⟩,
  ⟨1002, 512, 6, 6, 48⟩,
  ⟨1002, 514, 4, 6, 78⟩,
  ⟨1002, 520, 4, 6, 78⟩,
  ⟨1002, 522, 4, 6, 92⟩,
  ⟨1002, 544, 4, 6, 78⟩,
  ⟨1002, 546, 4, 6, 92⟩,
  ⟨1002, 552, 4, 6, 94⟩,
  ⟨1002, 554, 4, 6, 102⟩,
  ⟨1002, 576, 4, 8, 70⟩,
  ⟨1002, 578, 4, 8, 86⟩,
  ⟨1002, 584, 4, 8, 86⟩,
  ⟨1002, 586, 4, 8, 94⟩,
  ⟨1002, 640, 4, 8, 70⟩,
  ⟨1002, 642, 4, 8, 86⟩,
  ⟨1002, 648, 4, 8, 86⟩,
  ⟨1002, 650, 4, 8, 94⟩,
  ⟨1002, 672, 4, 8, 84⟩,
  ⟨1002, 674, 4, 8, 92⟩,
  ⟨1002, 680, 4, 8, 92⟩,
  ⟨1002, 768, 4, 6, 78⟩,
  ⟨1002, 770, 4, 6, 94⟩,
  ⟨1002, 776, 4, 6, 92⟩,
  ⟨1002, 778, 4, 6, 102⟩,
  ⟨1002, 800, 4, 8, 92⟩,
  ⟨1002, 802, 4, 8, 100⟩,
  ⟨1002, 808, 4, 8, 100⟩,
  ⟨1002, 832, 4, 8, 84⟩,
  ⟨1002, 834, 4, 8, 92⟩,
  ⟨1002, 840, 4, 8, 92⟩]

theorem erdos1011PriceS10A4L9Range1002Keys : erdos1011PriceS10A4L9Range1002Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range1002Domain 1002 1 := by decide +kernel

theorem erdos1011PriceS10A4L9Range1002Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range1002Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range1002 {R J : Nat}
    (hR : 1002 ≤ R ∧ R < 1003) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range1002Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range1002Keys erdos1011PriceS10A4L9Range1002Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range1002
