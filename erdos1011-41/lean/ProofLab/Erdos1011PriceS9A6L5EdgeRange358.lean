import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange358Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange358Table : List Erdos1011PriceWitness := [
  ⟨358, 2, 6, 6, 36⟩,
  ⟨358, 4, 6, 6, 36⟩,
  ⟨358, 32, 6, 6, 36⟩,
  ⟨358, 34, 6, 8, 56⟩,
  ⟨358, 36, 6, 8, 56⟩,
  ⟨358, 64, 6, 6, 36⟩,
  ⟨358, 66, 6, 8, 56⟩,
  ⟨358, 68, 6, 8, 56⟩,
  ⟨358, 96, 6, 8, 56⟩,
  ⟨358, 98, 6, 8, 68⟩,
  ⟨358, 100, 6, 8, 68⟩,
  ⟨358, 256, 6, 6, 36⟩,
  ⟨358, 258, 6, 8, 56⟩,
  ⟨358, 260, 6, 8, 56⟩,
  ⟨358, 288, 6, 8, 56⟩,
  ⟨358, 290, 6, 8, 68⟩,
  ⟨358, 292, 6, 8, 68⟩,
  ⟨358, 320, 6, 8, 56⟩,
  ⟨358, 322, 6, 8, 68⟩,
  ⟨358, 324, 6, 8, 68⟩,
  ⟨358, 352, 4, 10, 64⟩,
  ⟨358, 354, 4, 10, 66⟩,
  ⟨358, 356, 4, 10, 66⟩,
  ⟨359, 1, 6, 4, 36⟩,
  ⟨359, 2, 6, 6, 36⟩,
  ⟨359, 4, 6, 4, 36⟩,
  ⟨359, 5, 4, 6, 60⟩,
  ⟨359, 32, 6, 6, 36⟩,
  ⟨359, 33, 4, 6, 60⟩,
  ⟨359, 34, 4, 6, 60⟩,
  ⟨359, 36, 4, 6, 60⟩,
  ⟨359, 37, 4, 6, 72⟩,
  ⟨359, 64, 6, 6, 36⟩,
  ⟨359, 65, 4, 6, 60⟩,
  ⟨359, 66, 4, 6, 60⟩,
  ⟨359, 68, 4, 6, 60⟩,
  ⟨359, 69, 4, 6, 72⟩,
  ⟨359, 96, 4, 6, 60⟩,
  ⟨359, 97, 4, 8, 72⟩,
  ⟨359, 98, 4, 8, 72⟩,
  ⟨359, 100, 4, 8, 72⟩,
  ⟨359, 101, 4, 8, 78⟩,
  ⟨359, 256, 6, 6, 36⟩,
  ⟨359, 257, 4, 6, 60⟩,
  ⟨359, 258, 4, 6, 60⟩,
  ⟨359, 260, 4, 6, 60⟩,
  ⟨359, 261, 4, 6, 72⟩,
  ⟨359, 288, 4, 6, 60⟩,
  ⟨359, 289, 4, 8, 72⟩,
  ⟨359, 290, 4, 8, 72⟩,
  ⟨359, 292, 4, 8, 72⟩,
  ⟨359, 293, 4, 8, 78⟩,
  ⟨359, 320, 4, 6, 60⟩,
  ⟨359, 321, 4, 8, 72⟩,
  ⟨359, 322, 4, 8, 72⟩,
  ⟨359, 324, 4, 8, 72⟩,
  ⟨359, 325, 4, 8, 78⟩,
  ⟨359, 352, 4, 8, 72⟩,
  ⟨359, 353, 2, 10, 80⟩,
  ⟨359, 354, 2, 10, 78⟩,
  ⟨359, 356, 2, 10, 80⟩,
  ⟨359, 357, 2, 10, 80⟩,
  ⟨360, 8, 8, 6, 30⟩,
  ⟨360, 32, 8, 8, 32⟩,
  ⟨360, 40, 8, 8, 48⟩,
  ⟨360, 64, 8, 8, 32⟩,
  ⟨360, 72, 8, 8, 48⟩,
  ⟨360, 96, 6, 10, 50⟩,
  ⟨360, 104, 6, 10, 54⟩,
  ⟨360, 256, 8, 8, 32⟩,
  ⟨360, 264, 8, 8, 48⟩,
  ⟨360, 288, 6, 10, 50⟩,
  ⟨360, 296, 6, 10, 54⟩,
  ⟨360, 320, 6, 10, 50⟩,
  ⟨360, 328, 6, 10, 54⟩,
  ⟨360, 352, 4, 10, 52⟩,
  ⟨360, 360, 0, 12, 48⟩]

theorem erdos1011PriceS9A6L5EdgeRange358Keys : erdos1011PriceS9A6L5EdgeRange358Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange358Domain 358 3 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange358Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange358Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange358 {R J : Nat}
    (hR : 358 ≤ R ∧ R < 361) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange358Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange358Keys erdos1011PriceS9A6L5EdgeRange358Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange358
