import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range376Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range376Table : List Erdos1011PriceWitness := [
  ⟨376, 8, 8, 8, 40⟩,
  ⟨376, 16, 8, 8, 40⟩,
  ⟨376, 32, 8, 8, 40⟩,
  ⟨376, 40, 8, 8, 64⟩,
  ⟨376, 48, 8, 8, 64⟩,
  ⟨376, 64, 8, 8, 40⟩,
  ⟨376, 72, 8, 8, 64⟩,
  ⟨376, 80, 8, 8, 64⟩,
  ⟨376, 96, 8, 8, 64⟩,
  ⟨376, 104, 8, 8, 72⟩,
  ⟨376, 112, 8, 8, 72⟩,
  ⟨376, 256, 8, 8, 40⟩,
  ⟨376, 264, 8, 8, 64⟩,
  ⟨376, 272, 8, 8, 64⟩,
  ⟨376, 288, 8, 8, 64⟩,
  ⟨376, 296, 8, 8, 72⟩,
  ⟨376, 304, 8, 8, 72⟩,
  ⟨376, 320, 8, 8, 64⟩,
  ⟨376, 328, 8, 8, 72⟩,
  ⟨376, 336, 8, 8, 72⟩,
  ⟨376, 352, 6, 8, 68⟩,
  ⟨376, 360, 6, 8, 60⟩,
  ⟨376, 368, 6, 8, 60⟩,
  ⟨377, 1, 8, 6, 48⟩,
  ⟨377, 8, 8, 6, 48⟩,
  ⟨377, 9, 6, 8, 80⟩,
  ⟨377, 16, 8, 8, 48⟩,
  ⟨377, 32, 8, 8, 48⟩,
  ⟨377, 33, 6, 8, 78⟩,
  ⟨377, 40, 6, 8, 78⟩,
  ⟨377, 41, 6, 8, 90⟩,
  ⟨377, 48, 6, 8, 76⟩,
  ⟨377, 64, 8, 8, 48⟩,
  ⟨377, 65, 6, 8, 78⟩,
  ⟨377, 72, 6, 8, 78⟩,
  ⟨377, 73, 6, 8, 90⟩,
  ⟨377, 80, 6, 8, 76⟩,
  ⟨377, 96, 6, 8, 76⟩,
  ⟨377, 97, 6, 8, 88⟩,
  ⟨377, 104, 6, 8, 88⟩,
  ⟨377, 105, 6, 8, 88⟩,
  ⟨377, 112, 6, 8, 86⟩,
  ⟨377, 256, 8, 8, 48⟩,
  ⟨377, 257, 6, 8, 78⟩,
  ⟨377, 264, 6, 8, 78⟩,
  ⟨377, 265, 6, 8, 90⟩,
  ⟨377, 272, 6, 8, 76⟩,
  ⟨377, 288, 6, 8, 76⟩,
  ⟨377, 289, 6, 8, 88⟩,
  ⟨377, 296, 6, 8, 88⟩,
  ⟨377, 297, 6, 8, 88⟩,
  ⟨377, 304, 6, 8, 86⟩,
  ⟨377, 320, 6, 8, 76⟩,
  ⟨377, 321, 6, 8, 88⟩,
  ⟨377, 328, 6, 8, 88⟩,
  ⟨377, 329, 6, 8, 88⟩,
  ⟨377, 336, 6, 8, 86⟩,
  ⟨377, 352, 6, 8, 86⟩,
  ⟨377, 353, 6, 8, 86⟩,
  ⟨377, 360, 6, 8, 86⟩,
  ⟨377, 368, 4, 8, 84⟩]

theorem erdos1011PriceS10A4L5Range376Keys : erdos1011PriceS10A4L5Range376Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range376Domain 376 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range376Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range376Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range376 {R J : Nat}
    (hR : 376 ≤ R ∧ R < 378) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range376Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range376Keys erdos1011PriceS10A4L5Range376Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range376
