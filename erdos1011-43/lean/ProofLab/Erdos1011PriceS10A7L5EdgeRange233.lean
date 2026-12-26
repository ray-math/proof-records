import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange233Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange233Table : List Erdos1011PriceWitness := [
  ⟨233, 1, 10, 6, 48⟩,
  ⟨233, 8, 10, 6, 48⟩,
  ⟨233, 9, 8, 8, 76⟩,
  ⟨233, 32, 8, 10, 50⟩,
  ⟨233, 33, 8, 10, 76⟩,
  ⟨233, 40, 8, 10, 76⟩,
  ⟨233, 41, 8, 10, 86⟩,
  ⟨233, 64, 8, 10, 50⟩,
  ⟨233, 65, 8, 10, 76⟩,
  ⟨233, 72, 8, 10, 76⟩,
  ⟨233, 73, 8, 10, 86⟩,
  ⟨233, 96, 8, 10, 76⟩,
  ⟨233, 97, 8, 10, 88⟩,
  ⟨233, 104, 8, 10, 88⟩,
  ⟨233, 105, 8, 12, 84⟩,
  ⟨233, 128, 8, 10, 50⟩,
  ⟨233, 129, 8, 10, 76⟩,
  ⟨233, 136, 8, 10, 76⟩,
  ⟨233, 137, 8, 10, 86⟩,
  ⟨233, 160, 8, 10, 76⟩,
  ⟨233, 161, 8, 10, 88⟩,
  ⟨233, 168, 8, 10, 88⟩,
  ⟨233, 169, 8, 12, 84⟩,
  ⟨233, 192, 8, 10, 76⟩,
  ⟨233, 193, 8, 10, 88⟩,
  ⟨233, 200, 8, 10, 88⟩,
  ⟨233, 201, 8, 12, 84⟩,
  ⟨233, 224, 6, 12, 80⟩,
  ⟨233, 225, 4, 12, 80⟩,
  ⟨233, 232, 4, 12, 80⟩,
  ⟨233, 233, 0, 12, 70⟩,
  ⟨234, 2, 10, 6, 48⟩,
  ⟨234, 8, 10, 6, 48⟩,
  ⟨234, 10, 8, 8, 76⟩,
  ⟨234, 32, 8, 10, 50⟩,
  ⟨234, 34, 8, 10, 76⟩,
  ⟨234, 40, 8, 10, 76⟩,
  ⟨234, 42, 8, 10, 86⟩,
  ⟨234, 64, 8, 10, 50⟩,
  ⟨234, 66, 8, 10, 76⟩,
  ⟨234, 72, 8, 10, 76⟩,
  ⟨234, 74, 8, 10, 86⟩,
  ⟨234, 96, 8, 10, 76⟩,
  ⟨234, 98, 8, 10, 88⟩,
  ⟨234, 104, 8, 10, 88⟩,
  ⟨234, 106, 8, 12, 84⟩,
  ⟨234, 128, 8, 10, 50⟩,
  ⟨234, 130, 8, 10, 76⟩,
  ⟨234, 136, 8, 10, 76⟩,
  ⟨234, 138, 8, 10, 86⟩,
  ⟨234, 160, 8, 10, 76⟩,
  ⟨234, 162, 8, 10, 88⟩,
  ⟨234, 168, 8, 10, 88⟩,
  ⟨234, 170, 8, 12, 84⟩,
  ⟨234, 192, 8, 10, 76⟩,
  ⟨234, 194, 8, 10, 88⟩,
  ⟨234, 200, 8, 10, 88⟩,
  ⟨234, 202, 8, 12, 84⟩,
  ⟨234, 224, 6, 12, 80⟩,
  ⟨234, 226, 4, 12, 80⟩,
  ⟨234, 232, 4, 12, 80⟩,
  ⟨234, 234, 0, 12, 70⟩]

theorem erdos1011PriceS10A7L5EdgeRange233Keys : erdos1011PriceS10A7L5EdgeRange233Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange233Domain 233 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange233Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange233Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange233 {R J : Nat}
    (hR : 233 ≤ R ∧ R < 235) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange233Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange233Keys erdos1011PriceS10A7L5EdgeRange233Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange233
