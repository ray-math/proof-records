import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range369Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range369Table : List Erdos1011PriceWitness := [
  ⟨369, 1, 8, 8, 40⟩,
  ⟨369, 16, 8, 8, 40⟩,
  ⟨369, 32, 8, 8, 40⟩,
  ⟨369, 33, 8, 8, 64⟩,
  ⟨369, 48, 8, 8, 64⟩,
  ⟨369, 64, 8, 8, 40⟩,
  ⟨369, 65, 8, 8, 64⟩,
  ⟨369, 80, 8, 8, 64⟩,
  ⟨369, 96, 8, 8, 64⟩,
  ⟨369, 97, 8, 8, 72⟩,
  ⟨369, 112, 8, 8, 72⟩,
  ⟨369, 256, 8, 8, 40⟩,
  ⟨369, 257, 8, 8, 64⟩,
  ⟨369, 272, 8, 8, 64⟩,
  ⟨369, 288, 8, 8, 64⟩,
  ⟨369, 289, 8, 8, 72⟩,
  ⟨369, 304, 8, 8, 72⟩,
  ⟨369, 320, 8, 8, 64⟩,
  ⟨369, 321, 8, 8, 72⟩,
  ⟨369, 336, 8, 8, 72⟩,
  ⟨369, 352, 6, 8, 68⟩,
  ⟨369, 353, 6, 8, 60⟩,
  ⟨369, 368, 6, 8, 60⟩,
  ⟨370, 2, 8, 6, 40⟩,
  ⟨370, 16, 8, 6, 40⟩,
  ⟨370, 18, 8, 8, 64⟩,
  ⟨370, 32, 8, 8, 40⟩,
  ⟨370, 34, 8, 8, 64⟩,
  ⟨370, 48, 8, 8, 64⟩,
  ⟨370, 50, 8, 8, 72⟩,
  ⟨370, 64, 8, 8, 40⟩,
  ⟨370, 66, 8, 8, 64⟩,
  ⟨370, 80, 8, 8, 64⟩,
  ⟨370, 82, 8, 8, 72⟩,
  ⟨370, 96, 8, 8, 64⟩,
  ⟨370, 98, 8, 8, 72⟩,
  ⟨370, 112, 8, 8, 72⟩,
  ⟨370, 114, 8, 8, 64⟩,
  ⟨370, 256, 8, 8, 40⟩,
  ⟨370, 258, 8, 8, 64⟩,
  ⟨370, 272, 8, 8, 64⟩,
  ⟨370, 274, 8, 8, 72⟩,
  ⟨370, 288, 8, 8, 64⟩,
  ⟨370, 290, 8, 8, 72⟩,
  ⟨370, 304, 8, 8, 72⟩,
  ⟨370, 306, 8, 8, 64⟩,
  ⟨370, 320, 8, 8, 64⟩,
  ⟨370, 322, 8, 8, 72⟩,
  ⟨370, 336, 8, 8, 72⟩,
  ⟨370, 338, 8, 8, 64⟩,
  ⟨370, 352, 6, 8, 64⟩,
  ⟨370, 354, 4, 8, 58⟩,
  ⟨370, 368, 4, 8, 58⟩]

theorem erdos1011PriceS10A4L5Range369Keys : erdos1011PriceS10A4L5Range369Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range369Domain 369 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range369Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range369Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range369 {R J : Nat}
    (hR : 369 ≤ R ∧ R < 371) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range369Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range369Keys erdos1011PriceS10A4L5Range369Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range369
