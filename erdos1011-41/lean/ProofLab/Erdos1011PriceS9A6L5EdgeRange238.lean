import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange238Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange238Table : List Erdos1011PriceWitness := [
  ⟨238, 2, 6, 4, 36⟩,
  ⟨238, 4, 6, 6, 36⟩,
  ⟨238, 8, 6, 4, 36⟩,
  ⟨238, 10, 4, 6, 60⟩,
  ⟨238, 32, 6, 6, 36⟩,
  ⟨238, 34, 4, 6, 60⟩,
  ⟨238, 36, 4, 6, 60⟩,
  ⟨238, 40, 4, 6, 60⟩,
  ⟨238, 42, 4, 6, 72⟩,
  ⟨238, 64, 6, 6, 36⟩,
  ⟨238, 66, 4, 6, 60⟩,
  ⟨238, 68, 4, 6, 60⟩,
  ⟨238, 72, 4, 6, 60⟩,
  ⟨238, 74, 4, 6, 72⟩,
  ⟨238, 96, 4, 6, 60⟩,
  ⟨238, 98, 4, 8, 72⟩,
  ⟨238, 100, 4, 8, 72⟩,
  ⟨238, 104, 4, 8, 72⟩,
  ⟨238, 106, 4, 8, 78⟩,
  ⟨238, 128, 6, 6, 36⟩,
  ⟨238, 130, 4, 6, 60⟩,
  ⟨238, 132, 4, 6, 60⟩,
  ⟨238, 136, 4, 6, 60⟩,
  ⟨238, 138, 4, 6, 72⟩,
  ⟨238, 160, 4, 6, 60⟩,
  ⟨238, 162, 4, 8, 72⟩,
  ⟨238, 164, 4, 8, 72⟩,
  ⟨238, 168, 4, 8, 72⟩,
  ⟨238, 170, 4, 8, 78⟩,
  ⟨238, 192, 4, 6, 60⟩,
  ⟨238, 194, 4, 8, 72⟩,
  ⟨238, 196, 4, 8, 72⟩,
  ⟨238, 200, 4, 8, 72⟩,
  ⟨238, 202, 4, 8, 78⟩,
  ⟨238, 224, 4, 8, 72⟩,
  ⟨238, 226, 2, 10, 80⟩,
  ⟨238, 228, 2, 10, 78⟩,
  ⟨238, 232, 2, 10, 80⟩,
  ⟨238, 234, 2, 10, 80⟩]

theorem erdos1011PriceS9A6L5EdgeRange238Keys : erdos1011PriceS9A6L5EdgeRange238Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange238Domain 238 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange238Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange238Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange238 {R J : Nat}
    (hR : 238 ≤ R ∧ R < 239) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange238Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange238Keys erdos1011PriceS9A6L5EdgeRange238Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange238
