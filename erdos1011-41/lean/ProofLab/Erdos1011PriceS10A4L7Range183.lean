import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range183Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range183Table : List Erdos1011PriceWitness := [
  ⟨183, 1, 8, 6, 48⟩,
  ⟨183, 2, 8, 8, 48⟩,
  ⟨183, 4, 8, 6, 48⟩,
  ⟨183, 5, 8, 8, 80⟩,
  ⟨183, 16, 8, 6, 48⟩,
  ⟨183, 17, 8, 8, 80⟩,
  ⟨183, 18, 6, 8, 78⟩,
  ⟨183, 20, 8, 8, 80⟩,
  ⟨183, 21, 6, 8, 96⟩,
  ⟨183, 32, 8, 6, 48⟩,
  ⟨183, 33, 8, 8, 80⟩,
  ⟨183, 34, 6, 8, 78⟩,
  ⟨183, 36, 8, 8, 80⟩,
  ⟨183, 37, 6, 8, 96⟩,
  ⟨183, 128, 8, 8, 48⟩,
  ⟨183, 129, 6, 8, 78⟩,
  ⟨183, 130, 6, 8, 72⟩,
  ⟨183, 132, 6, 8, 78⟩,
  ⟨183, 133, 6, 8, 90⟩,
  ⟨183, 144, 6, 8, 78⟩,
  ⟨183, 145, 6, 8, 90⟩,
  ⟨183, 146, 6, 8, 84⟩,
  ⟨183, 148, 6, 8, 90⟩,
  ⟨183, 149, 6, 8, 90⟩,
  ⟨183, 160, 6, 8, 78⟩,
  ⟨183, 161, 6, 8, 90⟩,
  ⟨183, 162, 6, 8, 84⟩,
  ⟨183, 164, 6, 8, 90⟩,
  ⟨183, 165, 6, 8, 90⟩,
  ⟨184, 8, 8, 8, 32⟩,
  ⟨184, 16, 8, 8, 32⟩,
  ⟨184, 32, 8, 8, 32⟩,
  ⟨184, 40, 8, 8, 48⟩,
  ⟨184, 128, 8, 8, 32⟩,
  ⟨184, 136, 8, 8, 48⟩,
  ⟨184, 144, 8, 8, 48⟩,
  ⟨184, 160, 8, 8, 48⟩,
  ⟨184, 168, 8, 8, 48⟩,
  ⟨185, 1, 8, 6, 40⟩,
  ⟨185, 8, 8, 8, 40⟩,
  ⟨185, 9, 8, 8, 64⟩,
  ⟨185, 16, 8, 8, 40⟩,
  ⟨185, 17, 8, 8, 64⟩,
  ⟨185, 32, 8, 8, 40⟩,
  ⟨185, 33, 8, 8, 64⟩,
  ⟨185, 40, 8, 8, 64⟩,
  ⟨185, 41, 8, 8, 72⟩,
  ⟨185, 128, 8, 8, 40⟩,
  ⟨185, 129, 8, 8, 64⟩,
  ⟨185, 136, 8, 8, 64⟩,
  ⟨185, 137, 8, 8, 72⟩,
  ⟨185, 144, 8, 8, 64⟩,
  ⟨185, 145, 6, 8, 72⟩,
  ⟨185, 160, 8, 8, 64⟩,
  ⟨185, 161, 8, 8, 72⟩,
  ⟨185, 168, 8, 8, 72⟩,
  ⟨185, 169, 8, 8, 64⟩,
  ⟨186, 2, 8, 6, 40⟩,
  ⟨186, 8, 8, 8, 40⟩,
  ⟨186, 10, 8, 8, 64⟩,
  ⟨186, 16, 8, 8, 40⟩,
  ⟨186, 18, 8, 8, 64⟩,
  ⟨186, 32, 8, 8, 40⟩,
  ⟨186, 34, 8, 8, 64⟩,
  ⟨186, 40, 8, 8, 64⟩,
  ⟨186, 42, 8, 8, 72⟩,
  ⟨186, 128, 8, 8, 40⟩,
  ⟨186, 130, 8, 8, 64⟩,
  ⟨186, 136, 8, 8, 64⟩,
  ⟨186, 138, 8, 8, 72⟩,
  ⟨186, 144, 8, 8, 64⟩,
  ⟨186, 146, 6, 8, 72⟩,
  ⟨186, 160, 8, 8, 64⟩,
  ⟨186, 162, 8, 8, 72⟩,
  ⟨186, 168, 8, 8, 72⟩,
  ⟨186, 170, 8, 8, 64⟩]

theorem erdos1011PriceS10A4L7Range183Keys : erdos1011PriceS10A4L7Range183Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range183Domain 183 4 := by decide +kernel

theorem erdos1011PriceS10A4L7Range183Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range183Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range183 {R J : Nat}
    (hR : 183 ≤ R ∧ R < 187) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range183Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range183Keys erdos1011PriceS10A4L7Range183Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range183
