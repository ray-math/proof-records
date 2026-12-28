import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange252Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange252Table : List Erdos1011PriceWitness := [
  ⟨252, 4, 6, 4, 36⟩,
  ⟨252, 8, 6, 6, 36⟩,
  ⟨252, 16, 6, 4, 36⟩,
  ⟨252, 20, 4, 6, 60⟩,
  ⟨252, 32, 6, 6, 36⟩,
  ⟨252, 36, 4, 6, 60⟩,
  ⟨252, 40, 4, 6, 60⟩,
  ⟨252, 48, 4, 6, 60⟩,
  ⟨252, 52, 4, 6, 72⟩,
  ⟨252, 64, 6, 6, 36⟩,
  ⟨252, 68, 4, 6, 60⟩,
  ⟨252, 72, 4, 6, 60⟩,
  ⟨252, 80, 4, 6, 60⟩,
  ⟨252, 84, 4, 6, 72⟩,
  ⟨252, 96, 4, 6, 60⟩,
  ⟨252, 100, 4, 8, 72⟩,
  ⟨252, 104, 4, 8, 72⟩,
  ⟨252, 112, 4, 8, 72⟩,
  ⟨252, 116, 4, 8, 78⟩,
  ⟨252, 128, 6, 6, 36⟩,
  ⟨252, 132, 4, 6, 60⟩,
  ⟨252, 136, 4, 6, 60⟩,
  ⟨252, 144, 4, 6, 60⟩,
  ⟨252, 148, 4, 6, 72⟩,
  ⟨252, 160, 4, 6, 60⟩,
  ⟨252, 164, 4, 8, 72⟩,
  ⟨252, 168, 4, 8, 72⟩,
  ⟨252, 176, 4, 8, 72⟩,
  ⟨252, 180, 4, 8, 78⟩,
  ⟨252, 192, 4, 6, 60⟩,
  ⟨252, 196, 4, 8, 72⟩,
  ⟨252, 200, 4, 8, 72⟩,
  ⟨252, 208, 4, 8, 72⟩,
  ⟨252, 212, 4, 8, 78⟩,
  ⟨252, 224, 4, 8, 72⟩,
  ⟨252, 228, 2, 10, 80⟩,
  ⟨252, 232, 2, 10, 78⟩,
  ⟨252, 240, 2, 10, 80⟩,
  ⟨252, 244, 2, 10, 80⟩]

theorem erdos1011PriceS9A6L5EdgeRange252Keys : erdos1011PriceS9A6L5EdgeRange252Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange252Domain 252 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange252Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange252Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange252 {R J : Nat}
    (hR : 252 ≤ R ∧ R < 253) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange252Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange252Keys erdos1011PriceS9A6L5EdgeRange252Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange252
