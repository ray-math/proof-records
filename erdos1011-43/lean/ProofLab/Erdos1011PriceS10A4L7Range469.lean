import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range469Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range469Table : List Erdos1011PriceWitness := [
  ⟨469, 1, 8, 6, 48⟩,
  ⟨469, 4, 8, 4, 46⟩,
  ⟨469, 5, 8, 6, 80⟩,
  ⟨469, 16, 8, 4, 46⟩,
  ⟨469, 17, 8, 6, 78⟩,
  ⟨469, 20, 8, 6, 76⟩,
  ⟨469, 21, 6, 6, 96⟩,
  ⟨469, 64, 8, 6, 48⟩,
  ⟨469, 68, 8, 6, 78⟩,
  ⟨469, 80, 8, 6, 80⟩,
  ⟨469, 84, 6, 6, 96⟩,
  ⟨469, 128, 8, 8, 48⟩,
  ⟨469, 129, 6, 8, 74⟩,
  ⟨469, 132, 6, 8, 76⟩,
  ⟨469, 133, 6, 8, 88⟩,
  ⟨469, 144, 6, 8, 76⟩,
  ⟨469, 145, 6, 8, 88⟩,
  ⟨469, 148, 6, 8, 90⟩,
  ⟨469, 149, 6, 8, 90⟩,
  ⟨469, 192, 6, 8, 74⟩,
  ⟨469, 196, 6, 8, 88⟩,
  ⟨469, 208, 6, 8, 88⟩,
  ⟨469, 212, 6, 8, 90⟩,
  ⟨469, 256, 8, 8, 48⟩,
  ⟨469, 257, 6, 8, 74⟩,
  ⟨469, 260, 6, 8, 76⟩,
  ⟨469, 261, 6, 8, 88⟩,
  ⟨469, 272, 6, 8, 76⟩,
  ⟨469, 273, 6, 8, 88⟩,
  ⟨469, 276, 6, 8, 90⟩,
  ⟨469, 277, 6, 8, 90⟩,
  ⟨469, 320, 6, 8, 74⟩,
  ⟨469, 324, 6, 8, 88⟩,
  ⟨469, 336, 6, 8, 88⟩,
  ⟨469, 340, 6, 8, 90⟩,
  ⟨469, 384, 6, 8, 68⟩,
  ⟨469, 385, 4, 8, 74⟩,
  ⟨469, 388, 4, 8, 82⟩,
  ⟨469, 389, 4, 8, 76⟩,
  ⟨469, 400, 4, 8, 82⟩,
  ⟨469, 401, 4, 8, 76⟩,
  ⟨469, 404, 4, 8, 84⟩,
  ⟨469, 448, 4, 8, 74⟩,
  ⟨469, 452, 4, 8, 76⟩,
  ⟨469, 464, 4, 8, 76⟩]

theorem erdos1011PriceS10A4L7Range469Keys : erdos1011PriceS10A4L7Range469Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range469Domain 469 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range469Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range469Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range469 {R J : Nat}
    (hR : 469 ≤ R ∧ R < 470) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range469Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range469Keys erdos1011PriceS10A4L7Range469Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range469
