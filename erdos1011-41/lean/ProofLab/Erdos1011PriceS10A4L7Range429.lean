import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range429Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range429Table : List Erdos1011PriceWitness := [
  ⟨429, 1, 8, 4, 46⟩,
  ⟨429, 4, 8, 6, 48⟩,
  ⟨429, 5, 8, 6, 80⟩,
  ⟨429, 8, 8, 6, 48⟩,
  ⟨429, 9, 8, 6, 78⟩,
  ⟨429, 32, 8, 4, 46⟩,
  ⟨429, 33, 8, 6, 76⟩,
  ⟨429, 36, 8, 6, 78⟩,
  ⟨429, 37, 6, 6, 96⟩,
  ⟨429, 40, 8, 6, 80⟩,
  ⟨429, 41, 6, 6, 96⟩,
  ⟨429, 128, 8, 8, 48⟩,
  ⟨429, 129, 6, 8, 76⟩,
  ⟨429, 132, 6, 8, 74⟩,
  ⟨429, 133, 6, 8, 88⟩,
  ⟨429, 136, 6, 8, 74⟩,
  ⟨429, 137, 6, 8, 88⟩,
  ⟨429, 160, 6, 8, 76⟩,
  ⟨429, 161, 6, 8, 90⟩,
  ⟨429, 164, 6, 8, 88⟩,
  ⟨429, 165, 6, 8, 90⟩,
  ⟨429, 168, 6, 8, 88⟩,
  ⟨429, 169, 6, 8, 90⟩,
  ⟨429, 256, 8, 8, 48⟩,
  ⟨429, 257, 6, 8, 76⟩,
  ⟨429, 260, 6, 8, 74⟩,
  ⟨429, 261, 6, 8, 88⟩,
  ⟨429, 264, 6, 8, 74⟩,
  ⟨429, 265, 6, 8, 88⟩,
  ⟨429, 288, 6, 8, 76⟩,
  ⟨429, 289, 6, 8, 90⟩,
  ⟨429, 292, 6, 8, 88⟩,
  ⟨429, 293, 6, 8, 90⟩,
  ⟨429, 296, 6, 8, 88⟩,
  ⟨429, 297, 6, 8, 90⟩,
  ⟨429, 384, 6, 8, 68⟩,
  ⟨429, 385, 4, 8, 82⟩,
  ⟨429, 388, 4, 8, 74⟩,
  ⟨429, 389, 4, 8, 76⟩,
  ⟨429, 392, 4, 8, 74⟩,
  ⟨429, 393, 4, 8, 76⟩,
  ⟨429, 416, 4, 8, 82⟩,
  ⟨429, 417, 4, 8, 84⟩,
  ⟨429, 420, 4, 8, 76⟩,
  ⟨429, 424, 4, 8, 76⟩]

theorem erdos1011PriceS10A4L7Range429Keys : erdos1011PriceS10A4L7Range429Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range429Domain 429 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range429Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range429Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range429 {R J : Nat}
    (hR : 429 ≤ R ∧ R < 430) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range429Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range429Keys erdos1011PriceS10A4L7Range429Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range429
