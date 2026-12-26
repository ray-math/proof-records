import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range238Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range238Table : List Erdos1011PriceWitness := [
  ⟨238, 2, 6, 6, 48⟩,
  ⟨238, 4, 6, 8, 46⟩,
  ⟨238, 8, 8, 6, 46⟩,
  ⟨238, 10, 6, 6, 74⟩,
  ⟨238, 32, 8, 6, 46⟩,
  ⟨238, 34, 6, 6, 74⟩,
  ⟨238, 36, 6, 8, 72⟩,
  ⟨238, 40, 6, 6, 76⟩,
  ⟨238, 42, 6, 8, 90⟩,
  ⟨238, 64, 6, 8, 46⟩,
  ⟨238, 66, 6, 8, 72⟩,
  ⟨238, 68, 6, 8, 72⟩,
  ⟨238, 72, 6, 8, 72⟩,
  ⟨238, 74, 6, 8, 88⟩,
  ⟨238, 128, 6, 6, 48⟩,
  ⟨238, 130, 6, 8, 72⟩,
  ⟨238, 132, 6, 8, 72⟩,
  ⟨238, 136, 6, 6, 74⟩,
  ⟨238, 138, 6, 8, 86⟩,
  ⟨238, 160, 6, 6, 74⟩,
  ⟨238, 162, 6, 8, 86⟩,
  ⟨238, 164, 6, 8, 88⟩,
  ⟨238, 168, 6, 8, 90⟩,
  ⟨238, 170, 6, 8, 94⟩,
  ⟨239, 1, 6, 4, 48⟩,
  ⟨239, 2, 6, 6, 48⟩,
  ⟨239, 4, 6, 6, 48⟩,
  ⟨239, 5, 6, 6, 80⟩,
  ⟨239, 8, 6, 4, 48⟩,
  ⟨239, 9, 6, 6, 78⟩,
  ⟨239, 10, 6, 6, 80⟩,
  ⟨239, 32, 6, 4, 48⟩,
  ⟨239, 33, 6, 6, 78⟩,
  ⟨239, 34, 6, 6, 80⟩,
  ⟨239, 36, 6, 6, 80⟩,
  ⟨239, 37, 4, 8, 98⟩,
  ⟨239, 40, 6, 6, 80⟩,
  ⟨239, 41, 6, 6, 100⟩,
  ⟨239, 42, 4, 8, 100⟩,
  ⟨239, 64, 6, 6, 48⟩,
  ⟨239, 65, 6, 6, 80⟩,
  ⟨239, 66, 4, 8, 76⟩,
  ⟨239, 68, 4, 8, 76⟩,
  ⟨239, 69, 4, 8, 92⟩,
  ⟨239, 72, 6, 6, 80⟩,
  ⟨239, 73, 4, 8, 96⟩,
  ⟨239, 74, 4, 8, 92⟩,
  ⟨239, 128, 6, 4, 48⟩,
  ⟨239, 129, 6, 6, 80⟩,
  ⟨239, 130, 6, 6, 80⟩,
  ⟨239, 132, 6, 6, 80⟩,
  ⟨239, 133, 4, 8, 100⟩,
  ⟨239, 136, 6, 6, 78⟩,
  ⟨239, 137, 6, 6, 100⟩,
  ⟨239, 138, 4, 8, 98⟩,
  ⟨239, 160, 6, 6, 78⟩,
  ⟨239, 161, 6, 6, 100⟩,
  ⟨239, 162, 4, 8, 98⟩,
  ⟨239, 164, 4, 8, 98⟩,
  ⟨239, 165, 4, 8, 108⟩,
  ⟨239, 168, 6, 6, 100⟩,
  ⟨239, 169, 5, 8, 112⟩,
  ⟨239, 170, 4, 8, 108⟩,
  ⟨240, 16, 8, 8, 36⟩,
  ⟨240, 32, 8, 8, 36⟩,
  ⟨240, 64, 8, 8, 36⟩,
  ⟨240, 80, 8, 10, 54⟩,
  ⟨240, 128, 8, 8, 36⟩,
  ⟨240, 144, 8, 8, 54⟩,
  ⟨240, 160, 8, 10, 54⟩]

theorem erdos1011PriceS10A5L9Range238Keys : erdos1011PriceS10A5L9Range238Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range238Domain 238 3 := by decide +kernel

theorem erdos1011PriceS10A5L9Range238Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range238Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range238 {R J : Nat}
    (hR : 238 ≤ R ∧ R < 241) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range238Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range238Keys erdos1011PriceS10A5L9Range238Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range238
