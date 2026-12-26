import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange113Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange113Table : List Erdos1011PriceWitness := [
  ⟨113, 1, 10, 10, 44⟩,
  ⟨113, 16, 10, 10, 44⟩,
  ⟨113, 32, 10, 10, 44⟩,
  ⟨113, 33, 10, 12, 66⟩,
  ⟨113, 48, 10, 12, 66⟩,
  ⟨113, 64, 10, 10, 44⟩,
  ⟨113, 65, 10, 12, 66⟩,
  ⟨113, 80, 10, 12, 66⟩,
  ⟨113, 96, 8, 12, 66⟩,
  ⟨113, 97, 8, 12, 70⟩,
  ⟨113, 112, 8, 12, 70⟩,
  ⟨114, 2, 10, 8, 48⟩,
  ⟨114, 16, 10, 8, 48⟩,
  ⟨114, 18, 10, 10, 68⟩,
  ⟨114, 32, 10, 12, 46⟩,
  ⟨114, 34, 10, 12, 68⟩,
  ⟨114, 48, 10, 12, 68⟩,
  ⟨114, 50, 10, 12, 70⟩,
  ⟨114, 64, 10, 12, 46⟩,
  ⟨114, 66, 10, 12, 68⟩,
  ⟨114, 80, 10, 12, 68⟩,
  ⟨114, 82, 10, 12, 70⟩,
  ⟨114, 96, 8, 12, 64⟩,
  ⟨114, 98, 8, 12, 68⟩,
  ⟨114, 112, 8, 12, 68⟩,
  ⟨114, 114, 0, 14, 56⟩,
  ⟨115, 1, 10, 10, 50⟩,
  ⟨115, 2, 10, 8, 50⟩,
  ⟨115, 16, 10, 8, 50⟩,
  ⟨115, 18, 8, 10, 80⟩,
  ⟨115, 32, 10, 10, 50⟩,
  ⟨115, 33, 8, 10, 80⟩,
  ⟨115, 34, 8, 10, 80⟩,
  ⟨115, 48, 8, 10, 80⟩,
  ⟨115, 50, 8, 10, 92⟩,
  ⟨115, 64, 10, 10, 50⟩,
  ⟨115, 65, 8, 10, 80⟩,
  ⟨115, 66, 8, 10, 80⟩,
  ⟨115, 80, 8, 10, 80⟩,
  ⟨115, 82, 8, 10, 92⟩,
  ⟨115, 96, 8, 10, 80⟩,
  ⟨115, 97, 8, 12, 92⟩,
  ⟨115, 98, 8, 12, 92⟩,
  ⟨115, 112, 8, 12, 92⟩,
  ⟨115, 114, 8, 12, 90⟩,
  ⟨116, 4, 10, 8, 48⟩,
  ⟨116, 16, 10, 8, 48⟩,
  ⟨116, 20, 10, 10, 68⟩,
  ⟨116, 32, 10, 12, 46⟩,
  ⟨116, 36, 10, 12, 68⟩,
  ⟨116, 48, 10, 12, 68⟩,
  ⟨116, 52, 10, 12, 70⟩,
  ⟨116, 64, 10, 12, 46⟩,
  ⟨116, 68, 10, 12, 68⟩,
  ⟨116, 80, 10, 12, 68⟩,
  ⟨116, 84, 10, 12, 70⟩,
  ⟨116, 96, 8, 12, 64⟩,
  ⟨116, 100, 8, 12, 68⟩,
  ⟨116, 112, 8, 12, 68⟩,
  ⟨116, 116, 0, 14, 56⟩]

theorem erdos1011PriceS10A7L5EdgeRange113Keys : erdos1011PriceS10A7L5EdgeRange113Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange113Domain 113 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange113Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange113Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange113 {R J : Nat}
    (hR : 113 ≤ R ∧ R < 117) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange113Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange113Keys erdos1011PriceS10A7L5EdgeRange113Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange113
