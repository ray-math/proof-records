import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range500Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range500Table : List Erdos1011PriceWitness := [
  ⟨500, 4, 8, 4, 46⟩,
  ⟨500, 16, 8, 6, 46⟩,
  ⟨500, 20, 6, 6, 76⟩,
  ⟨500, 32, 6, 8, 48⟩,
  ⟨500, 36, 6, 8, 74⟩,
  ⟨500, 64, 8, 6, 48⟩,
  ⟨500, 68, 6, 6, 74⟩,
  ⟨500, 80, 6, 6, 76⟩,
  ⟨500, 84, 6, 8, 90⟩,
  ⟨500, 128, 6, 8, 48⟩,
  ⟨500, 132, 6, 8, 74⟩,
  ⟨500, 144, 6, 8, 74⟩,
  ⟨500, 148, 6, 8, 88⟩,
  ⟨500, 160, 6, 8, 70⟩,
  ⟨500, 164, 6, 8, 84⟩,
  ⟨500, 192, 6, 8, 72⟩,
  ⟨500, 196, 6, 8, 86⟩,
  ⟨500, 208, 6, 8, 86⟩,
  ⟨500, 212, 6, 8, 88⟩,
  ⟨500, 256, 6, 8, 48⟩,
  ⟨500, 260, 6, 8, 74⟩,
  ⟨500, 272, 6, 8, 74⟩,
  ⟨500, 276, 6, 8, 88⟩,
  ⟨500, 288, 6, 8, 70⟩,
  ⟨500, 292, 6, 8, 84⟩,
  ⟨500, 320, 6, 8, 72⟩,
  ⟨500, 324, 6, 8, 86⟩,
  ⟨500, 336, 6, 8, 86⟩,
  ⟨500, 340, 6, 8, 88⟩,
  ⟨500, 384, 6, 8, 70⟩,
  ⟨500, 388, 6, 8, 84⟩,
  ⟨500, 400, 6, 8, 84⟩,
  ⟨500, 404, 6, 8, 86⟩,
  ⟨500, 416, 4, 8, 76⟩,
  ⟨500, 420, 4, 8, 78⟩,
  ⟨500, 448, 6, 8, 82⟩,
  ⟨500, 452, 6, 8, 84⟩,
  ⟨500, 464, 4, 8, 84⟩]

theorem erdos1011PriceS10A4L7Range500Keys : erdos1011PriceS10A4L7Range500Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range500Domain 500 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range500Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range500Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range500 {R J : Nat}
    (hR : 500 ≤ R ∧ R < 501) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range500Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range500Keys erdos1011PriceS10A4L7Range500Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range500
