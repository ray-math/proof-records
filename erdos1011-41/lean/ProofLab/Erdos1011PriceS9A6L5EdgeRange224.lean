import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange224Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange224Table : List Erdos1011PriceWitness := [
  ⟨224, 32, 8, 8, 24⟩,
  ⟨224, 64, 8, 8, 24⟩,
  ⟨224, 96, 8, 10, 36⟩,
  ⟨224, 128, 8, 8, 24⟩,
  ⟨224, 160, 8, 10, 36⟩,
  ⟨224, 192, 8, 10, 36⟩,
  ⟨224, 224, 0, 12, 36⟩,
  ⟨225, 1, 8, 6, 30⟩,
  ⟨225, 32, 8, 8, 32⟩,
  ⟨225, 33, 8, 8, 48⟩,
  ⟨225, 64, 8, 8, 32⟩,
  ⟨225, 65, 8, 8, 48⟩,
  ⟨225, 96, 6, 10, 50⟩,
  ⟨225, 97, 6, 10, 54⟩,
  ⟨225, 128, 8, 8, 32⟩,
  ⟨225, 129, 8, 8, 48⟩,
  ⟨225, 160, 6, 10, 50⟩,
  ⟨225, 161, 6, 10, 54⟩,
  ⟨225, 192, 6, 10, 50⟩,
  ⟨225, 193, 6, 10, 54⟩,
  ⟨225, 224, 4, 10, 52⟩,
  ⟨225, 225, 0, 12, 48⟩,
  ⟨226, 2, 8, 6, 30⟩,
  ⟨226, 32, 8, 8, 32⟩,
  ⟨226, 34, 8, 8, 48⟩,
  ⟨226, 64, 8, 8, 32⟩,
  ⟨226, 66, 8, 8, 48⟩,
  ⟨226, 96, 6, 10, 50⟩,
  ⟨226, 98, 6, 10, 54⟩,
  ⟨226, 128, 8, 8, 32⟩,
  ⟨226, 130, 8, 8, 48⟩,
  ⟨226, 160, 6, 10, 50⟩,
  ⟨226, 162, 6, 10, 54⟩,
  ⟨226, 192, 6, 10, 50⟩,
  ⟨226, 194, 6, 10, 54⟩,
  ⟨226, 224, 4, 10, 52⟩,
  ⟨226, 226, 0, 12, 48⟩,
  ⟨227, 1, 6, 6, 36⟩,
  ⟨227, 2, 6, 6, 36⟩,
  ⟨227, 32, 6, 6, 36⟩,
  ⟨227, 33, 6, 8, 56⟩,
  ⟨227, 34, 6, 8, 56⟩,
  ⟨227, 64, 6, 6, 36⟩,
  ⟨227, 65, 6, 8, 56⟩,
  ⟨227, 66, 6, 8, 56⟩,
  ⟨227, 96, 6, 8, 56⟩,
  ⟨227, 97, 6, 8, 68⟩,
  ⟨227, 98, 6, 8, 68⟩,
  ⟨227, 128, 6, 6, 36⟩,
  ⟨227, 129, 6, 8, 56⟩,
  ⟨227, 130, 6, 8, 56⟩,
  ⟨227, 160, 6, 8, 56⟩,
  ⟨227, 161, 6, 8, 68⟩,
  ⟨227, 162, 6, 8, 68⟩,
  ⟨227, 192, 6, 8, 56⟩,
  ⟨227, 193, 6, 8, 68⟩,
  ⟨227, 194, 6, 8, 68⟩,
  ⟨227, 224, 4, 10, 64⟩,
  ⟨227, 225, 4, 10, 66⟩,
  ⟨227, 226, 4, 10, 66⟩,
  ⟨228, 4, 8, 6, 30⟩,
  ⟨228, 32, 8, 8, 32⟩,
  ⟨228, 36, 8, 8, 48⟩,
  ⟨228, 64, 8, 8, 32⟩,
  ⟨228, 68, 8, 8, 48⟩,
  ⟨228, 96, 6, 10, 50⟩,
  ⟨228, 100, 6, 10, 54⟩,
  ⟨228, 128, 8, 8, 32⟩,
  ⟨228, 132, 8, 8, 48⟩,
  ⟨228, 160, 6, 10, 50⟩,
  ⟨228, 164, 6, 10, 54⟩,
  ⟨228, 192, 6, 10, 50⟩,
  ⟨228, 196, 6, 10, 54⟩,
  ⟨228, 224, 4, 10, 52⟩,
  ⟨228, 228, 0, 12, 48⟩]

theorem erdos1011PriceS9A6L5EdgeRange224Keys : erdos1011PriceS9A6L5EdgeRange224Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange224Domain 224 5 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange224Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange224Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange224 {R J : Nat}
    (hR : 224 ≤ R ∧ R < 229) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange224Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange224Keys erdos1011PriceS9A6L5EdgeRange224Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange224
