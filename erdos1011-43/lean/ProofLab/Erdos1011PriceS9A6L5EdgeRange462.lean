import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange462Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange462Table : List Erdos1011PriceWitness := [
  ⟨462, 2, 6, 4, 36⟩,
  ⟨462, 4, 6, 6, 36⟩,
  ⟨462, 8, 6, 4, 36⟩,
  ⟨462, 10, 4, 6, 60⟩,
  ⟨462, 64, 6, 6, 36⟩,
  ⟨462, 66, 4, 6, 60⟩,
  ⟨462, 68, 4, 6, 60⟩,
  ⟨462, 72, 4, 6, 60⟩,
  ⟨462, 74, 4, 6, 72⟩,
  ⟨462, 128, 6, 6, 36⟩,
  ⟨462, 130, 4, 6, 60⟩,
  ⟨462, 132, 4, 6, 60⟩,
  ⟨462, 136, 4, 6, 60⟩,
  ⟨462, 138, 4, 6, 72⟩,
  ⟨462, 192, 4, 6, 60⟩,
  ⟨462, 194, 4, 8, 72⟩,
  ⟨462, 196, 4, 8, 72⟩,
  ⟨462, 200, 4, 8, 72⟩,
  ⟨462, 202, 4, 8, 78⟩,
  ⟨462, 256, 6, 6, 36⟩,
  ⟨462, 258, 4, 6, 60⟩,
  ⟨462, 260, 4, 6, 60⟩,
  ⟨462, 264, 4, 6, 60⟩,
  ⟨462, 266, 4, 6, 72⟩,
  ⟨462, 320, 4, 6, 60⟩,
  ⟨462, 322, 4, 8, 72⟩,
  ⟨462, 324, 4, 8, 72⟩,
  ⟨462, 328, 4, 8, 72⟩,
  ⟨462, 330, 4, 8, 78⟩,
  ⟨462, 384, 4, 6, 60⟩,
  ⟨462, 386, 4, 8, 72⟩,
  ⟨462, 388, 4, 8, 72⟩,
  ⟨462, 392, 4, 8, 72⟩,
  ⟨462, 394, 4, 8, 78⟩,
  ⟨462, 448, 4, 8, 72⟩,
  ⟨462, 450, 2, 10, 80⟩,
  ⟨462, 452, 2, 10, 78⟩,
  ⟨462, 456, 2, 10, 80⟩,
  ⟨462, 458, 2, 10, 80⟩]

theorem erdos1011PriceS9A6L5EdgeRange462Keys : erdos1011PriceS9A6L5EdgeRange462Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange462Domain 462 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange462Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange462Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange462 {R J : Nat}
    (hR : 462 ≤ R ∧ R < 463) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange462Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange462Keys erdos1011PriceS9A6L5EdgeRange462Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange462
