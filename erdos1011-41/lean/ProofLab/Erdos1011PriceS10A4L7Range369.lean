import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range369Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range369Table : List Erdos1011PriceWitness := [
  ⟨369, 1, 8, 8, 40⟩,
  ⟨369, 16, 8, 8, 40⟩,
  ⟨369, 17, 8, 8, 64⟩,
  ⟨369, 32, 8, 8, 40⟩,
  ⟨369, 33, 8, 8, 64⟩,
  ⟨369, 64, 8, 8, 40⟩,
  ⟨369, 80, 8, 8, 64⟩,
  ⟨369, 256, 8, 8, 40⟩,
  ⟨369, 257, 8, 8, 64⟩,
  ⟨369, 272, 8, 8, 64⟩,
  ⟨369, 273, 8, 8, 72⟩,
  ⟨369, 288, 8, 8, 64⟩,
  ⟨369, 289, 8, 8, 72⟩,
  ⟨369, 320, 8, 8, 64⟩,
  ⟨369, 336, 8, 8, 72⟩,
  ⟨370, 2, 8, 6, 40⟩,
  ⟨370, 16, 8, 8, 40⟩,
  ⟨370, 18, 8, 8, 64⟩,
  ⟨370, 32, 8, 8, 40⟩,
  ⟨370, 34, 8, 8, 64⟩,
  ⟨370, 64, 8, 8, 40⟩,
  ⟨370, 66, 8, 8, 64⟩,
  ⟨370, 80, 8, 8, 64⟩,
  ⟨370, 82, 8, 8, 72⟩,
  ⟨370, 256, 8, 8, 40⟩,
  ⟨370, 258, 8, 8, 64⟩,
  ⟨370, 272, 8, 8, 64⟩,
  ⟨370, 274, 8, 8, 72⟩,
  ⟨370, 288, 8, 8, 64⟩,
  ⟨370, 290, 6, 8, 72⟩,
  ⟨370, 320, 8, 8, 64⟩,
  ⟨370, 322, 8, 8, 72⟩,
  ⟨370, 336, 8, 8, 72⟩,
  ⟨370, 338, 8, 8, 64⟩,
  ⟨371, 1, 8, 8, 48⟩,
  ⟨371, 2, 8, 6, 48⟩,
  ⟨371, 16, 8, 6, 48⟩,
  ⟨371, 17, 6, 8, 78⟩,
  ⟨371, 18, 6, 8, 80⟩,
  ⟨371, 32, 8, 8, 48⟩,
  ⟨371, 33, 6, 8, 76⟩,
  ⟨371, 34, 6, 8, 78⟩,
  ⟨371, 64, 8, 8, 48⟩,
  ⟨371, 66, 6, 8, 78⟩,
  ⟨371, 80, 6, 8, 78⟩,
  ⟨371, 82, 6, 8, 90⟩,
  ⟨371, 256, 8, 8, 48⟩,
  ⟨371, 257, 6, 8, 76⟩,
  ⟨371, 258, 6, 8, 78⟩,
  ⟨371, 272, 6, 8, 78⟩,
  ⟨371, 273, 6, 8, 88⟩,
  ⟨371, 274, 6, 8, 90⟩,
  ⟨371, 288, 6, 8, 76⟩,
  ⟨371, 289, 6, 8, 86⟩,
  ⟨371, 290, 6, 8, 88⟩,
  ⟨371, 320, 6, 8, 76⟩,
  ⟨371, 322, 6, 8, 88⟩,
  ⟨371, 336, 6, 8, 88⟩,
  ⟨371, 338, 6, 8, 88⟩,
  ⟨372, 4, 8, 6, 40⟩,
  ⟨372, 16, 8, 8, 40⟩,
  ⟨372, 20, 8, 8, 64⟩,
  ⟨372, 32, 8, 8, 40⟩,
  ⟨372, 36, 8, 8, 64⟩,
  ⟨372, 64, 8, 8, 40⟩,
  ⟨372, 68, 8, 8, 64⟩,
  ⟨372, 80, 8, 8, 64⟩,
  ⟨372, 84, 8, 8, 72⟩,
  ⟨372, 256, 8, 8, 40⟩,
  ⟨372, 260, 8, 8, 64⟩,
  ⟨372, 272, 8, 8, 64⟩,
  ⟨372, 276, 8, 8, 72⟩,
  ⟨372, 288, 8, 8, 64⟩,
  ⟨372, 292, 6, 8, 72⟩,
  ⟨372, 320, 8, 8, 64⟩,
  ⟨372, 324, 8, 8, 72⟩,
  ⟨372, 336, 8, 8, 72⟩,
  ⟨372, 340, 8, 8, 64⟩]

theorem erdos1011PriceS10A4L7Range369Keys : erdos1011PriceS10A4L7Range369Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range369Domain 369 4 := by decide +kernel

theorem erdos1011PriceS10A4L7Range369Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range369Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range369 {R J : Nat}
    (hR : 369 ≤ R ∧ R < 373) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range369Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range369Keys erdos1011PriceS10A4L7Range369Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range369
