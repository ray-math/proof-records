import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange127Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange127Table : List Erdos1011PriceWitness := [
  ⟨127, 1, 6, 6, 56⟩,
  ⟨127, 2, 6, 6, 56⟩,
  ⟨127, 4, 6, 6, 56⟩,
  ⟨127, 5, 6, 8, 88⟩,
  ⟨127, 8, 6, 6, 56⟩,
  ⟨127, 9, 6, 8, 88⟩,
  ⟨127, 10, 6, 8, 88⟩,
  ⟨127, 16, 6, 6, 56⟩,
  ⟨127, 18, 6, 8, 88⟩,
  ⟨127, 20, 6, 8, 88⟩,
  ⟨127, 32, 6, 6, 56⟩,
  ⟨127, 33, 6, 8, 88⟩,
  ⟨127, 34, 6, 8, 88⟩,
  ⟨127, 36, 6, 8, 88⟩,
  ⟨127, 37, 6, 10, 112⟩,
  ⟨127, 40, 6, 8, 88⟩,
  ⟨127, 41, 6, 10, 112⟩,
  ⟨127, 42, 6, 10, 112⟩,
  ⟨127, 48, 6, 8, 88⟩,
  ⟨127, 50, 6, 10, 112⟩,
  ⟨127, 52, 6, 10, 112⟩,
  ⟨127, 64, 6, 6, 56⟩,
  ⟨127, 65, 6, 8, 88⟩,
  ⟨127, 66, 6, 8, 88⟩,
  ⟨127, 68, 6, 8, 88⟩,
  ⟨127, 69, 6, 10, 112⟩,
  ⟨127, 72, 6, 8, 88⟩,
  ⟨127, 73, 6, 10, 112⟩,
  ⟨127, 74, 6, 10, 112⟩,
  ⟨127, 80, 6, 8, 88⟩,
  ⟨127, 82, 6, 10, 112⟩,
  ⟨127, 84, 6, 10, 112⟩,
  ⟨127, 96, 6, 8, 88⟩,
  ⟨127, 97, 6, 10, 112⟩,
  ⟨127, 98, 6, 10, 112⟩,
  ⟨127, 100, 6, 10, 112⟩,
  ⟨127, 101, 5, 12, 126⟩,
  ⟨127, 104, 6, 10, 112⟩,
  ⟨127, 105, 5, 12, 126⟩,
  ⟨127, 106, 5, 12, 126⟩,
  ⟨127, 112, 6, 10, 112⟩,
  ⟨127, 114, 5, 12, 126⟩,
  ⟨127, 116, 5, 12, 126⟩,
  ⟨128, 128, 0, 12, 12⟩,
  ⟨129, 1, 10, 12, 54⟩,
  ⟨129, 128, 10, 12, 26⟩,
  ⟨129, 129, 0, 12, 24⟩,
  ⟨130, 2, 10, 12, 54⟩,
  ⟨130, 128, 10, 12, 26⟩,
  ⟨130, 130, 0, 12, 24⟩,
  ⟨131, 1, 10, 12, 50⟩,
  ⟨131, 2, 10, 12, 50⟩,
  ⟨131, 128, 10, 12, 40⟩,
  ⟨131, 129, 10, 12, 48⟩,
  ⟨131, 130, 10, 12, 48⟩,
  ⟨132, 4, 10, 12, 54⟩,
  ⟨132, 128, 10, 12, 26⟩,
  ⟨132, 132, 0, 12, 24⟩,
  ⟨133, 1, 10, 10, 56⟩,
  ⟨133, 4, 10, 10, 56⟩,
  ⟨133, 5, 10, 12, 66⟩,
  ⟨133, 128, 10, 12, 36⟩,
  ⟨133, 129, 10, 12, 46⟩,
  ⟨133, 132, 10, 12, 46⟩,
  ⟨133, 133, 0, 12, 36⟩,
  ⟨134, 2, 10, 12, 50⟩,
  ⟨134, 4, 10, 12, 50⟩,
  ⟨134, 128, 10, 12, 40⟩,
  ⟨134, 130, 10, 12, 48⟩,
  ⟨134, 132, 10, 12, 48⟩,
  ⟨135, 1, 10, 10, 52⟩,
  ⟨135, 2, 10, 12, 50⟩,
  ⟨135, 4, 10, 10, 52⟩,
  ⟨135, 5, 10, 12, 72⟩,
  ⟨135, 128, 10, 12, 50⟩,
  ⟨135, 129, 10, 12, 70⟩,
  ⟨135, 130, 10, 12, 68⟩,
  ⟨135, 132, 10, 12, 70⟩,
  ⟨135, 133, 10, 12, 70⟩]

theorem erdos1011PriceS10A6L5StarRange127Keys : erdos1011PriceS10A6L5StarRange127Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange127Domain 127 9 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange127Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange127Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange127 {R J : Nat}
    (hR : 127 ≤ R ∧ R < 136) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange127Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange127Keys erdos1011PriceS10A6L5StarRange127Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange127
