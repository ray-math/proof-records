import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range373Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range373Table : List Erdos1011PriceWitness := [
  ⟨373, 1, 8, 6, 48⟩,
  ⟨373, 4, 8, 4, 46⟩,
  ⟨373, 5, 8, 6, 80⟩,
  ⟨373, 16, 8, 6, 48⟩,
  ⟨373, 17, 8, 8, 80⟩,
  ⟨373, 20, 8, 6, 80⟩,
  ⟨373, 21, 8, 8, 96⟩,
  ⟨373, 32, 8, 8, 48⟩,
  ⟨373, 33, 8, 8, 80⟩,
  ⟨373, 36, 8, 8, 80⟩,
  ⟨373, 37, 6, 8, 96⟩,
  ⟨373, 64, 8, 8, 48⟩,
  ⟨373, 68, 8, 8, 80⟩,
  ⟨373, 80, 8, 8, 80⟩,
  ⟨373, 84, 6, 8, 96⟩,
  ⟨373, 256, 8, 8, 48⟩,
  ⟨373, 257, 8, 8, 80⟩,
  ⟨373, 260, 8, 8, 80⟩,
  ⟨373, 261, 6, 8, 96⟩,
  ⟨373, 272, 8, 8, 80⟩,
  ⟨373, 273, 6, 8, 94⟩,
  ⟨373, 276, 6, 8, 96⟩,
  ⟨373, 277, 6, 8, 96⟩,
  ⟨373, 288, 6, 8, 76⟩,
  ⟨373, 289, 6, 8, 88⟩,
  ⟨373, 292, 6, 8, 90⟩,
  ⟨373, 293, 6, 8, 90⟩,
  ⟨373, 320, 6, 8, 76⟩,
  ⟨373, 324, 6, 8, 90⟩,
  ⟨373, 336, 6, 8, 88⟩,
  ⟨373, 340, 6, 8, 90⟩,
  ⟨374, 2, 8, 6, 48⟩,
  ⟨374, 4, 8, 6, 48⟩,
  ⟨374, 16, 8, 6, 48⟩,
  ⟨374, 18, 8, 8, 80⟩,
  ⟨374, 20, 8, 8, 80⟩,
  ⟨374, 32, 8, 8, 48⟩,
  ⟨374, 34, 6, 8, 78⟩,
  ⟨374, 36, 6, 8, 78⟩,
  ⟨374, 64, 8, 6, 48⟩,
  ⟨374, 66, 8, 8, 80⟩,
  ⟨374, 68, 8, 8, 80⟩,
  ⟨374, 80, 8, 8, 80⟩,
  ⟨374, 82, 6, 8, 96⟩,
  ⟨374, 84, 6, 8, 96⟩,
  ⟨374, 256, 8, 8, 48⟩,
  ⟨374, 258, 6, 8, 78⟩,
  ⟨374, 260, 6, 8, 78⟩,
  ⟨374, 272, 6, 8, 78⟩,
  ⟨374, 274, 6, 8, 90⟩,
  ⟨374, 276, 6, 8, 90⟩,
  ⟨374, 288, 6, 8, 72⟩,
  ⟨374, 290, 6, 8, 84⟩,
  ⟨374, 292, 6, 8, 84⟩,
  ⟨374, 320, 6, 8, 78⟩,
  ⟨374, 322, 6, 8, 90⟩,
  ⟨374, 324, 6, 8, 90⟩,
  ⟨374, 336, 6, 8, 90⟩,
  ⟨374, 338, 6, 8, 90⟩,
  ⟨374, 340, 6, 8, 90⟩]

theorem erdos1011PriceS10A4L7Range373Keys : erdos1011PriceS10A4L7Range373Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range373Domain 373 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range373Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range373Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range373 {R J : Nat}
    (hR : 373 ≤ R ∧ R < 375) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range373Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range373Keys erdos1011PriceS10A4L7Range373Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range373
