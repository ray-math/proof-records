import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range371Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range371Table : List Erdos1011PriceWitness := [
  ⟨371, 1, 8, 8, 48⟩,
  ⟨371, 2, 8, 6, 48⟩,
  ⟨371, 16, 8, 6, 48⟩,
  ⟨371, 18, 6, 8, 80⟩,
  ⟨371, 32, 8, 8, 48⟩,
  ⟨371, 33, 6, 8, 76⟩,
  ⟨371, 34, 6, 8, 78⟩,
  ⟨371, 48, 6, 8, 78⟩,
  ⟨371, 50, 6, 8, 90⟩,
  ⟨371, 64, 8, 8, 48⟩,
  ⟨371, 65, 6, 8, 76⟩,
  ⟨371, 66, 6, 8, 78⟩,
  ⟨371, 80, 6, 8, 78⟩,
  ⟨371, 82, 6, 8, 90⟩,
  ⟨371, 96, 6, 8, 76⟩,
  ⟨371, 97, 6, 8, 86⟩,
  ⟨371, 98, 6, 8, 88⟩,
  ⟨371, 112, 6, 8, 88⟩,
  ⟨371, 114, 6, 8, 88⟩,
  ⟨371, 256, 8, 8, 48⟩,
  ⟨371, 257, 6, 8, 76⟩,
  ⟨371, 258, 6, 8, 78⟩,
  ⟨371, 272, 6, 8, 78⟩,
  ⟨371, 274, 6, 8, 90⟩,
  ⟨371, 288, 6, 8, 76⟩,
  ⟨371, 289, 6, 8, 86⟩,
  ⟨371, 290, 6, 8, 88⟩,
  ⟨371, 304, 6, 8, 88⟩,
  ⟨371, 306, 6, 8, 88⟩,
  ⟨371, 320, 6, 8, 76⟩,
  ⟨371, 321, 6, 8, 86⟩,
  ⟨371, 322, 6, 8, 88⟩,
  ⟨371, 336, 6, 8, 88⟩,
  ⟨371, 338, 6, 8, 88⟩,
  ⟨371, 352, 6, 8, 86⟩,
  ⟨371, 353, 4, 8, 84⟩,
  ⟨371, 354, 6, 8, 86⟩,
  ⟨371, 368, 6, 8, 86⟩,
  ⟨372, 4, 8, 6, 40⟩,
  ⟨372, 16, 8, 6, 40⟩,
  ⟨372, 20, 8, 8, 64⟩,
  ⟨372, 32, 8, 8, 40⟩,
  ⟨372, 36, 8, 8, 64⟩,
  ⟨372, 48, 8, 8, 64⟩,
  ⟨372, 52, 8, 8, 72⟩,
  ⟨372, 64, 8, 8, 40⟩,
  ⟨372, 68, 8, 8, 64⟩,
  ⟨372, 80, 8, 8, 64⟩,
  ⟨372, 84, 8, 8, 72⟩,
  ⟨372, 96, 8, 8, 64⟩,
  ⟨372, 100, 8, 8, 72⟩,
  ⟨372, 112, 8, 8, 72⟩,
  ⟨372, 116, 8, 8, 64⟩,
  ⟨372, 256, 8, 8, 40⟩,
  ⟨372, 260, 8, 8, 64⟩,
  ⟨372, 272, 8, 8, 64⟩,
  ⟨372, 276, 8, 8, 72⟩,
  ⟨372, 288, 8, 8, 64⟩,
  ⟨372, 292, 8, 8, 72⟩,
  ⟨372, 304, 8, 8, 72⟩,
  ⟨372, 308, 8, 8, 64⟩,
  ⟨372, 320, 8, 8, 64⟩,
  ⟨372, 324, 8, 8, 72⟩,
  ⟨372, 336, 8, 8, 72⟩,
  ⟨372, 340, 8, 8, 64⟩,
  ⟨372, 352, 6, 8, 64⟩,
  ⟨372, 356, 4, 8, 58⟩,
  ⟨372, 368, 4, 8, 58⟩]

theorem erdos1011PriceS10A4L5Range371Keys : erdos1011PriceS10A4L5Range371Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range371Domain 371 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range371Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range371Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range371 {R J : Nat}
    (hR : 371 ≤ R ∧ R < 373) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range371Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range371Keys erdos1011PriceS10A4L5Range371Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range371
