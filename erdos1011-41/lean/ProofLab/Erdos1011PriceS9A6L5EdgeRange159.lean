import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange159Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange159Table : List Erdos1011PriceWitness := [
  ⟨159, 1, 6, 6, 48⟩,
  ⟨159, 2, 6, 6, 48⟩,
  ⟨159, 4, 6, 6, 48⟩,
  ⟨159, 5, 6, 8, 74⟩,
  ⟨159, 8, 6, 6, 48⟩,
  ⟨159, 9, 6, 8, 74⟩,
  ⟨159, 10, 6, 8, 74⟩,
  ⟨159, 16, 6, 6, 48⟩,
  ⟨159, 18, 6, 8, 74⟩,
  ⟨159, 20, 6, 8, 74⟩,
  ⟨159, 128, 6, 6, 48⟩,
  ⟨159, 129, 6, 8, 74⟩,
  ⟨159, 130, 6, 8, 74⟩,
  ⟨159, 132, 6, 8, 74⟩,
  ⟨159, 133, 6, 10, 92⟩,
  ⟨159, 136, 6, 8, 74⟩,
  ⟨159, 137, 6, 10, 92⟩,
  ⟨159, 138, 6, 10, 92⟩,
  ⟨159, 144, 6, 8, 74⟩,
  ⟨159, 146, 6, 10, 92⟩,
  ⟨159, 148, 6, 10, 92⟩,
  ⟨160, 32, 10, 10, 20⟩,
  ⟨160, 128, 10, 10, 20⟩,
  ⟨160, 160, 0, 12, 24⟩,
  ⟨161, 1, 10, 8, 28⟩,
  ⟨161, 32, 10, 10, 30⟩,
  ⟨161, 33, 10, 10, 40⟩,
  ⟨161, 128, 10, 10, 30⟩,
  ⟨161, 129, 10, 10, 40⟩,
  ⟨161, 160, 6, 12, 40⟩,
  ⟨161, 161, 0, 12, 36⟩,
  ⟨162, 2, 10, 8, 28⟩,
  ⟨162, 32, 10, 10, 30⟩,
  ⟨162, 34, 10, 10, 40⟩,
  ⟨162, 128, 10, 10, 30⟩,
  ⟨162, 130, 10, 10, 40⟩,
  ⟨162, 160, 6, 12, 40⟩,
  ⟨162, 162, 0, 12, 36⟩,
  ⟨163, 1, 8, 8, 36⟩,
  ⟨163, 2, 8, 8, 36⟩,
  ⟨163, 32, 8, 8, 36⟩,
  ⟨163, 33, 8, 10, 54⟩,
  ⟨163, 34, 8, 10, 54⟩,
  ⟨163, 128, 8, 8, 36⟩,
  ⟨163, 129, 8, 10, 54⟩,
  ⟨163, 130, 8, 10, 54⟩,
  ⟨163, 160, 6, 10, 54⟩,
  ⟨163, 161, 6, 10, 58⟩,
  ⟨163, 162, 6, 10, 58⟩,
  ⟨164, 4, 10, 8, 28⟩,
  ⟨164, 32, 10, 10, 30⟩,
  ⟨164, 36, 10, 10, 40⟩,
  ⟨164, 128, 10, 10, 30⟩,
  ⟨164, 132, 10, 10, 40⟩,
  ⟨164, 160, 6, 12, 40⟩,
  ⟨164, 164, 0, 12, 36⟩,
  ⟨165, 1, 10, 6, 38⟩,
  ⟨165, 4, 10, 6, 38⟩,
  ⟨165, 5, 8, 8, 56⟩,
  ⟨165, 32, 8, 10, 38⟩,
  ⟨165, 33, 8, 10, 56⟩,
  ⟨165, 36, 8, 10, 56⟩,
  ⟨165, 37, 8, 10, 58⟩,
  ⟨165, 128, 8, 10, 38⟩,
  ⟨165, 129, 8, 10, 56⟩,
  ⟨165, 132, 8, 10, 56⟩,
  ⟨165, 133, 8, 10, 58⟩,
  ⟨165, 160, 6, 10, 52⟩,
  ⟨165, 161, 6, 10, 56⟩,
  ⟨165, 164, 6, 10, 56⟩,
  ⟨165, 165, 0, 12, 48⟩]

theorem erdos1011PriceS9A6L5EdgeRange159Keys : erdos1011PriceS9A6L5EdgeRange159Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange159Domain 159 7 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange159Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange159Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange159 {R J : Nat}
    (hR : 159 ≤ R ∧ R < 166) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange159Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange159Keys erdos1011PriceS9A6L5EdgeRange159Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange159
