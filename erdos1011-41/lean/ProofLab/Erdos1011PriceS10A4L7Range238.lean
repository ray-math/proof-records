import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range238Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range238Table : List Erdos1011PriceWitness := [
  ⟨238, 2, 8, 6, 48⟩,
  ⟨238, 4, 8, 8, 48⟩,
  ⟨238, 8, 8, 6, 48⟩,
  ⟨238, 10, 8, 8, 80⟩,
  ⟨238, 32, 8, 6, 48⟩,
  ⟨238, 34, 8, 8, 80⟩,
  ⟨238, 36, 6, 8, 78⟩,
  ⟨238, 40, 8, 8, 80⟩,
  ⟨238, 42, 6, 8, 96⟩,
  ⟨238, 64, 8, 6, 48⟩,
  ⟨238, 66, 8, 8, 80⟩,
  ⟨238, 68, 6, 8, 78⟩,
  ⟨238, 72, 8, 8, 80⟩,
  ⟨238, 74, 6, 8, 96⟩,
  ⟨238, 128, 8, 8, 48⟩,
  ⟨238, 130, 6, 8, 78⟩,
  ⟨238, 132, 6, 8, 72⟩,
  ⟨238, 136, 6, 8, 78⟩,
  ⟨238, 138, 6, 8, 90⟩,
  ⟨238, 160, 6, 8, 78⟩,
  ⟨238, 162, 6, 8, 90⟩,
  ⟨238, 164, 6, 8, 84⟩,
  ⟨238, 168, 6, 8, 90⟩,
  ⟨238, 170, 6, 8, 90⟩,
  ⟨238, 192, 6, 8, 78⟩,
  ⟨238, 194, 6, 8, 90⟩,
  ⟨238, 196, 6, 8, 84⟩,
  ⟨238, 200, 6, 8, 90⟩,
  ⟨238, 202, 6, 8, 90⟩,
  ⟨239, 1, 6, 6, 52⟩,
  ⟨239, 2, 6, 6, 52⟩,
  ⟨239, 4, 6, 6, 52⟩,
  ⟨239, 5, 6, 8, 82⟩,
  ⟨239, 8, 6, 4, 52⟩,
  ⟨239, 9, 6, 6, 84⟩,
  ⟨239, 10, 6, 6, 84⟩,
  ⟨239, 32, 6, 4, 52⟩,
  ⟨239, 33, 6, 6, 84⟩,
  ⟨239, 34, 6, 6, 84⟩,
  ⟨239, 36, 6, 6, 84⟩,
  ⟨239, 37, 6, 8, 102⟩,
  ⟨239, 40, 6, 6, 84⟩,
  ⟨239, 41, 6, 8, 104⟩,
  ⟨239, 42, 6, 8, 104⟩,
  ⟨239, 64, 6, 6, 52⟩,
  ⟨239, 66, 6, 8, 82⟩,
  ⟨239, 68, 6, 8, 82⟩,
  ⟨239, 72, 6, 6, 84⟩,
  ⟨239, 74, 6, 8, 102⟩,
  ⟨239, 128, 6, 6, 52⟩,
  ⟨239, 129, 6, 8, 82⟩,
  ⟨239, 130, 6, 8, 82⟩,
  ⟨239, 132, 6, 8, 82⟩,
  ⟨239, 133, 4, 8, 96⟩,
  ⟨239, 136, 6, 6, 84⟩,
  ⟨239, 137, 6, 8, 102⟩,
  ⟨239, 138, 6, 8, 102⟩,
  ⟨239, 160, 6, 6, 84⟩,
  ⟨239, 161, 6, 8, 102⟩,
  ⟨239, 162, 6, 8, 102⟩,
  ⟨239, 164, 6, 8, 102⟩,
  ⟨239, 165, 4, 8, 102⟩,
  ⟨239, 168, 6, 8, 104⟩,
  ⟨239, 169, 4, 8, 110⟩,
  ⟨239, 170, 4, 8, 110⟩,
  ⟨239, 192, 6, 8, 82⟩,
  ⟨239, 194, 4, 8, 96⟩,
  ⟨239, 196, 4, 8, 96⟩,
  ⟨239, 200, 6, 8, 102⟩,
  ⟨239, 202, 4, 8, 102⟩,
  ⟨240, 16, 8, 8, 32⟩,
  ⟨240, 32, 8, 8, 32⟩,
  ⟨240, 64, 8, 8, 32⟩,
  ⟨240, 80, 8, 8, 48⟩,
  ⟨240, 128, 8, 8, 32⟩,
  ⟨240, 144, 8, 8, 48⟩,
  ⟨240, 160, 8, 8, 48⟩,
  ⟨240, 192, 8, 8, 48⟩,
  ⟨240, 208, 8, 8, 48⟩]

theorem erdos1011PriceS10A4L7Range238Keys : erdos1011PriceS10A4L7Range238Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range238Domain 238 3 := by decide +kernel

theorem erdos1011PriceS10A4L7Range238Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range238Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range238 {R J : Nat}
    (hR : 238 ≤ R ∧ R < 241) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range238Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range238Keys erdos1011PriceS10A4L7Range238Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range238
