import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range508Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range508Table : List Erdos1011PriceWitness := [
  ⟨508, 4, 6, 4, 42⟩,
  ⟨508, 8, 6, 6, 42⟩,
  ⟨508, 16, 6, 6, 42⟩,
  ⟨508, 20, 4, 6, 72⟩,
  ⟨508, 32, 6, 6, 42⟩,
  ⟨508, 36, 4, 6, 72⟩,
  ⟨508, 40, 4, 6, 72⟩,
  ⟨508, 64, 6, 6, 42⟩,
  ⟨508, 68, 4, 6, 72⟩,
  ⟨508, 72, 4, 6, 72⟩,
  ⟨508, 80, 4, 6, 72⟩,
  ⟨508, 84, 4, 8, 88⟩,
  ⟨508, 128, 6, 6, 42⟩,
  ⟨508, 132, 4, 6, 72⟩,
  ⟨508, 136, 4, 6, 72⟩,
  ⟨508, 144, 4, 6, 72⟩,
  ⟨508, 148, 4, 8, 88⟩,
  ⟨508, 160, 4, 6, 72⟩,
  ⟨508, 164, 4, 8, 88⟩,
  ⟨508, 168, 4, 8, 88⟩,
  ⟨508, 256, 6, 4, 42⟩,
  ⟨508, 260, 4, 6, 72⟩,
  ⟨508, 264, 4, 6, 72⟩,
  ⟨508, 272, 4, 6, 72⟩,
  ⟨508, 276, 4, 6, 88⟩,
  ⟨508, 288, 4, 6, 72⟩,
  ⟨508, 292, 4, 6, 88⟩,
  ⟨508, 296, 4, 8, 88⟩,
  ⟨508, 320, 4, 6, 72⟩,
  ⟨508, 324, 4, 6, 88⟩,
  ⟨508, 328, 4, 8, 88⟩,
  ⟨508, 336, 4, 8, 88⟩,
  ⟨508, 340, 4, 8, 98⟩]

theorem erdos1011PriceS10A5L9Range508Keys : erdos1011PriceS10A5L9Range508Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range508Domain 508 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range508Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range508Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range508 {R J : Nat}
    (hR : 508 ≤ R ∧ R < 509) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range508Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range508Keys erdos1011PriceS10A5L9Range508Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range508
