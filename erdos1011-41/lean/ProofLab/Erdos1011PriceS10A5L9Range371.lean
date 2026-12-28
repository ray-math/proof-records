import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range371Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range371Table : List Erdos1011PriceWitness := [
  ⟨371, 1, 6, 8, 46⟩,
  ⟨371, 2, 6, 6, 48⟩,
  ⟨371, 16, 6, 6, 48⟩,
  ⟨371, 17, 6, 8, 72⟩,
  ⟨371, 18, 6, 8, 72⟩,
  ⟨371, 32, 6, 8, 46⟩,
  ⟨371, 33, 6, 8, 72⟩,
  ⟨371, 34, 6, 8, 72⟩,
  ⟨371, 64, 8, 6, 46⟩,
  ⟨371, 65, 6, 8, 72⟩,
  ⟨371, 66, 6, 6, 74⟩,
  ⟨371, 80, 6, 6, 74⟩,
  ⟨371, 81, 6, 8, 88⟩,
  ⟨371, 82, 6, 8, 86⟩,
  ⟨371, 256, 8, 6, 46⟩,
  ⟨371, 258, 6, 6, 74⟩,
  ⟨371, 272, 6, 6, 74⟩,
  ⟨371, 274, 6, 8, 86⟩,
  ⟨371, 288, 6, 8, 72⟩,
  ⟨371, 290, 6, 8, 88⟩,
  ⟨371, 320, 6, 6, 76⟩,
  ⟨371, 322, 6, 8, 90⟩,
  ⟨371, 336, 6, 8, 90⟩,
  ⟨371, 338, 6, 8, 94⟩,
  ⟨372, 4, 8, 6, 44⟩,
  ⟨372, 16, 8, 8, 44⟩,
  ⟨372, 20, 8, 8, 70⟩,
  ⟨372, 32, 8, 10, 42⟩,
  ⟨372, 36, 6, 10, 66⟩,
  ⟨372, 64, 8, 8, 44⟩,
  ⟨372, 68, 8, 8, 68⟩,
  ⟨372, 80, 8, 8, 68⟩,
  ⟨372, 84, 8, 8, 80⟩,
  ⟨372, 256, 8, 6, 44⟩,
  ⟨372, 260, 8, 6, 68⟩,
  ⟨372, 272, 8, 8, 68⟩,
  ⟨372, 276, 8, 8, 78⟩,
  ⟨372, 288, 6, 10, 66⟩,
  ⟨372, 292, 6, 10, 74⟩,
  ⟨372, 320, 8, 8, 70⟩,
  ⟨372, 324, 8, 8, 78⟩,
  ⟨372, 336, 8, 8, 80⟩,
  ⟨372, 340, 8, 10, 76⟩,
  ⟨373, 1, 8, 6, 50⟩,
  ⟨373, 4, 8, 4, 48⟩,
  ⟨373, 5, 6, 6, 82⟩,
  ⟨373, 16, 8, 6, 50⟩,
  ⟨373, 17, 6, 8, 80⟩,
  ⟨373, 20, 6, 6, 82⟩,
  ⟨373, 21, 6, 8, 96⟩,
  ⟨373, 32, 6, 8, 48⟩,
  ⟨373, 33, 6, 8, 74⟩,
  ⟨373, 36, 6, 8, 74⟩,
  ⟨373, 37, 6, 8, 90⟩,
  ⟨373, 64, 8, 6, 50⟩,
  ⟨373, 65, 6, 8, 80⟩,
  ⟨373, 68, 6, 6, 80⟩,
  ⟨373, 69, 6, 8, 94⟩,
  ⟨373, 80, 6, 8, 80⟩,
  ⟨373, 81, 6, 8, 92⟩,
  ⟨373, 84, 6, 8, 94⟩,
  ⟨373, 85, 6, 8, 98⟩,
  ⟨373, 256, 8, 6, 50⟩,
  ⟨373, 260, 6, 6, 80⟩,
  ⟨373, 272, 6, 8, 80⟩,
  ⟨373, 276, 6, 8, 94⟩,
  ⟨373, 288, 6, 8, 74⟩,
  ⟨373, 292, 6, 8, 88⟩,
  ⟨373, 320, 6, 8, 82⟩,
  ⟨373, 324, 6, 8, 96⟩,
  ⟨373, 336, 6, 8, 96⟩,
  ⟨373, 340, 6, 8, 100⟩]

theorem erdos1011PriceS10A5L9Range371Keys : erdos1011PriceS10A5L9Range371Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range371Domain 371 3 := by decide +kernel

theorem erdos1011PriceS10A5L9Range371Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range371Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range371 {R J : Nat}
    (hR : 371 ≤ R ∧ R < 374) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range371Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range371Keys erdos1011PriceS10A5L9Range371Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range371
