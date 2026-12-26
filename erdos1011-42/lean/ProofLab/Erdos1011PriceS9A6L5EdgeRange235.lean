import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange235Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange235Table : List Erdos1011PriceWitness := [
  ⟨235, 1, 6, 4, 42⟩,
  ⟨235, 2, 6, 4, 42⟩,
  ⟨235, 8, 6, 2, 40⟩,
  ⟨235, 9, 6, 4, 66⟩,
  ⟨235, 10, 6, 4, 66⟩,
  ⟨235, 32, 6, 6, 42⟩,
  ⟨235, 33, 6, 6, 68⟩,
  ⟨235, 34, 6, 6, 68⟩,
  ⟨235, 40, 6, 6, 66⟩,
  ⟨235, 41, 5, 6, 82⟩,
  ⟨235, 42, 5, 6, 82⟩,
  ⟨235, 64, 6, 6, 42⟩,
  ⟨235, 65, 6, 6, 68⟩,
  ⟨235, 66, 6, 6, 68⟩,
  ⟨235, 72, 6, 6, 66⟩,
  ⟨235, 73, 5, 6, 82⟩,
  ⟨235, 74, 5, 6, 82⟩,
  ⟨235, 96, 4, 8, 64⟩,
  ⟨235, 97, 4, 8, 76⟩,
  ⟨235, 98, 4, 8, 76⟩,
  ⟨235, 104, 4, 8, 76⟩,
  ⟨235, 105, 4, 8, 82⟩,
  ⟨235, 106, 4, 8, 82⟩,
  ⟨235, 128, 6, 6, 42⟩,
  ⟨235, 129, 6, 6, 68⟩,
  ⟨235, 130, 6, 6, 68⟩,
  ⟨235, 136, 6, 6, 66⟩,
  ⟨235, 137, 5, 6, 82⟩,
  ⟨235, 138, 5, 6, 82⟩,
  ⟨235, 160, 4, 8, 64⟩,
  ⟨235, 161, 4, 8, 76⟩,
  ⟨235, 162, 4, 8, 76⟩,
  ⟨235, 168, 4, 8, 76⟩,
  ⟨235, 169, 4, 8, 82⟩,
  ⟨235, 170, 4, 8, 82⟩,
  ⟨235, 192, 4, 8, 64⟩,
  ⟨235, 193, 4, 8, 76⟩,
  ⟨235, 194, 4, 8, 76⟩,
  ⟨235, 200, 4, 8, 76⟩,
  ⟨235, 201, 4, 8, 82⟩,
  ⟨235, 202, 4, 8, 82⟩,
  ⟨235, 224, 3, 10, 70⟩,
  ⟨235, 225, 2, 10, 72⟩,
  ⟨235, 226, 2, 10, 72⟩,
  ⟨235, 232, 2, 10, 74⟩,
  ⟨235, 233, 2, 10, 74⟩,
  ⟨235, 234, 2, 10, 74⟩,
  ⟨236, 4, 6, 6, 36⟩,
  ⟨236, 8, 6, 6, 36⟩,
  ⟨236, 32, 6, 6, 36⟩,
  ⟨236, 36, 6, 8, 56⟩,
  ⟨236, 40, 6, 8, 56⟩,
  ⟨236, 64, 6, 6, 36⟩,
  ⟨236, 68, 6, 8, 56⟩,
  ⟨236, 72, 6, 8, 56⟩,
  ⟨236, 96, 6, 8, 56⟩,
  ⟨236, 100, 6, 8, 68⟩,
  ⟨236, 104, 6, 8, 68⟩,
  ⟨236, 128, 6, 6, 36⟩,
  ⟨236, 132, 6, 8, 56⟩,
  ⟨236, 136, 6, 8, 56⟩,
  ⟨236, 160, 6, 8, 56⟩,
  ⟨236, 164, 6, 8, 68⟩,
  ⟨236, 168, 6, 8, 68⟩,
  ⟨236, 192, 6, 8, 56⟩,
  ⟨236, 196, 6, 8, 68⟩,
  ⟨236, 200, 6, 8, 68⟩,
  ⟨236, 224, 4, 10, 64⟩,
  ⟨236, 228, 4, 10, 66⟩,
  ⟨236, 232, 4, 10, 66⟩]

theorem erdos1011PriceS9A6L5EdgeRange235Keys : erdos1011PriceS9A6L5EdgeRange235Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange235Domain 235 2 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange235Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange235Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange235 {R J : Nat}
    (hR : 235 ≤ R ∧ R < 237) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange235Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange235Keys erdos1011PriceS9A6L5EdgeRange235Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange235
