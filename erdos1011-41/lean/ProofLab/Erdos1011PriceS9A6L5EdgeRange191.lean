import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange191Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange191Table : List Erdos1011PriceWitness := [
  ⟨191, 1, 4, 4, 42⟩,
  ⟨191, 2, 4, 4, 42⟩,
  ⟨191, 4, 4, 4, 42⟩,
  ⟨191, 5, 4, 6, 64⟩,
  ⟨191, 8, 4, 4, 42⟩,
  ⟨191, 9, 4, 6, 64⟩,
  ⟨191, 10, 4, 6, 64⟩,
  ⟨191, 16, 4, 4, 42⟩,
  ⟨191, 18, 4, 6, 64⟩,
  ⟨191, 20, 4, 6, 64⟩,
  ⟨191, 32, 4, 4, 42⟩,
  ⟨191, 33, 4, 6, 64⟩,
  ⟨191, 34, 4, 6, 64⟩,
  ⟨191, 36, 4, 6, 64⟩,
  ⟨191, 37, 4, 8, 82⟩,
  ⟨191, 40, 4, 6, 64⟩,
  ⟨191, 41, 4, 8, 82⟩,
  ⟨191, 42, 4, 8, 82⟩,
  ⟨191, 48, 4, 6, 64⟩,
  ⟨191, 50, 4, 8, 82⟩,
  ⟨191, 52, 4, 8, 82⟩,
  ⟨191, 128, 4, 4, 42⟩,
  ⟨191, 129, 4, 6, 64⟩,
  ⟨191, 130, 4, 6, 64⟩,
  ⟨191, 132, 4, 6, 64⟩,
  ⟨191, 133, 4, 8, 82⟩,
  ⟨191, 136, 4, 6, 64⟩,
  ⟨191, 137, 4, 8, 82⟩,
  ⟨191, 138, 4, 8, 82⟩,
  ⟨191, 144, 4, 6, 64⟩,
  ⟨191, 146, 4, 8, 82⟩,
  ⟨191, 148, 4, 8, 82⟩,
  ⟨191, 160, 4, 6, 64⟩,
  ⟨191, 161, 4, 8, 82⟩,
  ⟨191, 162, 4, 8, 82⟩,
  ⟨191, 164, 4, 8, 82⟩,
  ⟨191, 165, 4, 10, 96⟩,
  ⟨191, 168, 4, 8, 82⟩,
  ⟨191, 169, 4, 10, 96⟩,
  ⟨191, 170, 4, 10, 96⟩,
  ⟨191, 176, 4, 8, 82⟩,
  ⟨191, 178, 4, 10, 96⟩,
  ⟨191, 180, 4, 10, 96⟩,
  ⟨192, 64, 10, 10, 20⟩,
  ⟨192, 128, 10, 10, 20⟩,
  ⟨192, 192, 0, 12, 24⟩,
  ⟨193, 1, 10, 8, 28⟩,
  ⟨193, 64, 10, 10, 30⟩,
  ⟨193, 65, 10, 10, 40⟩,
  ⟨193, 128, 10, 10, 30⟩,
  ⟨193, 129, 10, 10, 40⟩,
  ⟨193, 192, 6, 12, 40⟩,
  ⟨193, 193, 0, 12, 36⟩,
  ⟨194, 2, 10, 8, 28⟩,
  ⟨194, 64, 10, 10, 30⟩,
  ⟨194, 66, 10, 10, 40⟩,
  ⟨194, 128, 10, 10, 30⟩,
  ⟨194, 130, 10, 10, 40⟩,
  ⟨194, 192, 6, 12, 40⟩,
  ⟨194, 194, 0, 12, 36⟩,
  ⟨195, 1, 8, 8, 36⟩,
  ⟨195, 2, 8, 8, 36⟩,
  ⟨195, 64, 8, 8, 36⟩,
  ⟨195, 65, 8, 10, 54⟩,
  ⟨195, 66, 8, 10, 54⟩,
  ⟨195, 128, 8, 8, 36⟩,
  ⟨195, 129, 8, 10, 54⟩,
  ⟨195, 130, 8, 10, 54⟩,
  ⟨195, 192, 6, 10, 54⟩,
  ⟨195, 193, 6, 10, 58⟩,
  ⟨195, 194, 6, 10, 58⟩,
  ⟨196, 4, 10, 8, 28⟩,
  ⟨196, 64, 10, 10, 30⟩,
  ⟨196, 68, 10, 10, 40⟩,
  ⟨196, 128, 10, 10, 30⟩,
  ⟨196, 132, 10, 10, 40⟩,
  ⟨196, 192, 6, 12, 40⟩,
  ⟨196, 196, 0, 12, 36⟩]

theorem erdos1011PriceS9A6L5EdgeRange191Keys : erdos1011PriceS9A6L5EdgeRange191Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange191Domain 191 6 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange191Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange191Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange191 {R J : Nat}
    (hR : 191 ≤ R ∧ R < 197) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange191Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange191Keys erdos1011PriceS9A6L5EdgeRange191Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange191
