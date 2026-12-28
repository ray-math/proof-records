import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range440Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range440Table : List Erdos1011PriceWitness := [
  ⟨440, 8, 8, 8, 40⟩,
  ⟨440, 16, 8, 8, 40⟩,
  ⟨440, 32, 8, 8, 40⟩,
  ⟨440, 40, 8, 8, 64⟩,
  ⟨440, 48, 8, 8, 64⟩,
  ⟨440, 128, 8, 8, 40⟩,
  ⟨440, 136, 8, 8, 64⟩,
  ⟨440, 144, 8, 8, 64⟩,
  ⟨440, 160, 8, 8, 64⟩,
  ⟨440, 168, 8, 8, 72⟩,
  ⟨440, 176, 8, 8, 72⟩,
  ⟨440, 256, 8, 8, 40⟩,
  ⟨440, 264, 8, 8, 64⟩,
  ⟨440, 272, 8, 8, 64⟩,
  ⟨440, 288, 8, 8, 64⟩,
  ⟨440, 296, 8, 8, 72⟩,
  ⟨440, 304, 8, 8, 72⟩,
  ⟨440, 384, 8, 8, 64⟩,
  ⟨440, 392, 8, 8, 72⟩,
  ⟨440, 400, 8, 8, 72⟩,
  ⟨440, 416, 6, 8, 68⟩,
  ⟨440, 424, 6, 8, 60⟩,
  ⟨440, 432, 6, 8, 60⟩,
  ⟨441, 1, 8, 6, 48⟩,
  ⟨441, 8, 8, 6, 48⟩,
  ⟨441, 9, 6, 8, 80⟩,
  ⟨441, 16, 8, 8, 48⟩,
  ⟨441, 32, 8, 8, 48⟩,
  ⟨441, 33, 6, 8, 78⟩,
  ⟨441, 40, 6, 8, 78⟩,
  ⟨441, 41, 6, 8, 90⟩,
  ⟨441, 48, 6, 8, 76⟩,
  ⟨441, 128, 8, 8, 48⟩,
  ⟨441, 129, 6, 8, 78⟩,
  ⟨441, 136, 6, 8, 78⟩,
  ⟨441, 137, 6, 8, 90⟩,
  ⟨441, 144, 6, 8, 76⟩,
  ⟨441, 160, 6, 8, 76⟩,
  ⟨441, 161, 6, 8, 88⟩,
  ⟨441, 168, 6, 8, 88⟩,
  ⟨441, 169, 6, 8, 88⟩,
  ⟨441, 176, 6, 8, 86⟩,
  ⟨441, 256, 8, 8, 48⟩,
  ⟨441, 257, 6, 8, 78⟩,
  ⟨441, 264, 6, 8, 78⟩,
  ⟨441, 265, 6, 8, 90⟩,
  ⟨441, 272, 6, 8, 76⟩,
  ⟨441, 288, 6, 8, 76⟩,
  ⟨441, 289, 6, 8, 88⟩,
  ⟨441, 296, 6, 8, 88⟩,
  ⟨441, 297, 6, 8, 88⟩,
  ⟨441, 304, 6, 8, 86⟩,
  ⟨441, 384, 6, 8, 76⟩,
  ⟨441, 385, 6, 8, 88⟩,
  ⟨441, 392, 6, 8, 88⟩,
  ⟨441, 393, 6, 8, 88⟩,
  ⟨441, 400, 6, 8, 86⟩,
  ⟨441, 416, 6, 8, 86⟩,
  ⟨441, 417, 6, 8, 86⟩,
  ⟨441, 424, 6, 8, 86⟩,
  ⟨441, 432, 4, 8, 84⟩]

theorem erdos1011PriceS10A4L5Range440Keys : erdos1011PriceS10A4L5Range440Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range440Domain 440 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range440Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range440Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range440 {R J : Nat}
    (hR : 440 ≤ R ∧ R < 442) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range440Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range440Keys erdos1011PriceS10A4L5Range440Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range440
