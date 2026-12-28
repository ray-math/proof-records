import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range377Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range377Table : List Erdos1011PriceWitness := [
  ⟨377, 1, 8, 6, 48⟩,
  ⟨377, 8, 8, 6, 48⟩,
  ⟨377, 9, 6, 8, 80⟩,
  ⟨377, 16, 8, 8, 48⟩,
  ⟨377, 17, 6, 8, 78⟩,
  ⟨377, 32, 8, 8, 48⟩,
  ⟨377, 33, 6, 8, 78⟩,
  ⟨377, 40, 6, 8, 78⟩,
  ⟨377, 41, 6, 8, 90⟩,
  ⟨377, 64, 8, 8, 48⟩,
  ⟨377, 72, 6, 8, 78⟩,
  ⟨377, 80, 6, 8, 76⟩,
  ⟨377, 256, 8, 8, 48⟩,
  ⟨377, 257, 6, 8, 78⟩,
  ⟨377, 264, 6, 8, 78⟩,
  ⟨377, 265, 6, 8, 90⟩,
  ⟨377, 272, 6, 8, 76⟩,
  ⟨377, 273, 6, 8, 88⟩,
  ⟨377, 288, 6, 8, 76⟩,
  ⟨377, 289, 6, 8, 88⟩,
  ⟨377, 296, 6, 8, 88⟩,
  ⟨377, 297, 6, 8, 88⟩,
  ⟨377, 320, 6, 8, 76⟩,
  ⟨377, 328, 6, 8, 88⟩,
  ⟨377, 336, 6, 8, 86⟩,
  ⟨378, 2, 8, 4, 46⟩,
  ⟨378, 8, 8, 6, 48⟩,
  ⟨378, 10, 8, 6, 80⟩,
  ⟨378, 16, 8, 8, 48⟩,
  ⟨378, 18, 8, 8, 80⟩,
  ⟨378, 32, 8, 8, 48⟩,
  ⟨378, 34, 8, 8, 80⟩,
  ⟨378, 40, 8, 8, 80⟩,
  ⟨378, 42, 6, 8, 96⟩,
  ⟨378, 64, 8, 6, 48⟩,
  ⟨378, 66, 8, 6, 80⟩,
  ⟨378, 72, 8, 8, 80⟩,
  ⟨378, 74, 8, 8, 96⟩,
  ⟨378, 80, 8, 8, 80⟩,
  ⟨378, 82, 6, 8, 96⟩,
  ⟨378, 256, 8, 8, 48⟩,
  ⟨378, 258, 8, 8, 80⟩,
  ⟨378, 264, 8, 8, 80⟩,
  ⟨378, 266, 6, 8, 96⟩,
  ⟨378, 272, 6, 8, 76⟩,
  ⟨378, 274, 6, 8, 90⟩,
  ⟨378, 288, 6, 8, 76⟩,
  ⟨378, 290, 6, 8, 90⟩,
  ⟨378, 296, 6, 8, 88⟩,
  ⟨378, 298, 6, 8, 90⟩,
  ⟨378, 320, 8, 8, 80⟩,
  ⟨378, 322, 6, 8, 96⟩,
  ⟨378, 328, 6, 8, 94⟩,
  ⟨378, 330, 6, 8, 96⟩,
  ⟨378, 336, 6, 8, 88⟩,
  ⟨378, 338, 6, 8, 90⟩]

theorem erdos1011PriceS10A4L7Range377Keys : erdos1011PriceS10A4L7Range377Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range377Domain 377 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range377Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range377Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range377 {R J : Nat}
    (hR : 377 ≤ R ∧ R < 379) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range377Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range377Keys erdos1011PriceS10A4L7Range377Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range377
