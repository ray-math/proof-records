import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range993Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range993Table : List Erdos1011PriceWitness := [
  ⟨993, 1, 6, 4, 34⟩,
  ⟨993, 32, 6, 6, 36⟩,
  ⟨993, 33, 6, 6, 60⟩,
  ⟨993, 64, 6, 6, 36⟩,
  ⟨993, 65, 6, 6, 60⟩,
  ⟨993, 96, 6, 8, 64⟩,
  ⟨993, 97, 4, 8, 78⟩,
  ⟨993, 128, 6, 6, 36⟩,
  ⟨993, 129, 6, 6, 60⟩,
  ⟨993, 160, 6, 8, 64⟩,
  ⟨993, 161, 4, 8, 78⟩,
  ⟨993, 192, 6, 8, 64⟩,
  ⟨993, 193, 4, 8, 78⟩,
  ⟨993, 224, 4, 8, 72⟩,
  ⟨993, 225, 4, 8, 76⟩,
  ⟨993, 256, 6, 6, 36⟩,
  ⟨993, 257, 6, 6, 60⟩,
  ⟨993, 288, 6, 8, 64⟩,
  ⟨993, 289, 4, 8, 78⟩,
  ⟨993, 320, 6, 8, 64⟩,
  ⟨993, 321, 4, 8, 78⟩,
  ⟨993, 352, 4, 8, 72⟩,
  ⟨993, 353, 4, 8, 76⟩,
  ⟨993, 384, 6, 8, 64⟩,
  ⟨993, 385, 4, 8, 78⟩,
  ⟨993, 416, 4, 8, 72⟩,
  ⟨993, 417, 4, 8, 76⟩,
  ⟨993, 448, 4, 8, 72⟩,
  ⟨993, 449, 4, 8, 76⟩,
  ⟨993, 480, 4, 8, 70⟩,
  ⟨993, 512, 6, 6, 36⟩,
  ⟨993, 513, 6, 6, 60⟩,
  ⟨993, 544, 6, 8, 64⟩,
  ⟨993, 545, 4, 8, 78⟩,
  ⟨993, 576, 6, 8, 64⟩,
  ⟨993, 577, 4, 8, 78⟩,
  ⟨993, 608, 4, 8, 72⟩,
  ⟨993, 609, 4, 8, 76⟩,
  ⟨993, 640, 6, 8, 64⟩,
  ⟨993, 641, 4, 8, 78⟩,
  ⟨993, 672, 4, 8, 72⟩,
  ⟨993, 673, 4, 8, 76⟩,
  ⟨993, 704, 4, 8, 72⟩,
  ⟨993, 705, 4, 8, 76⟩,
  ⟨993, 736, 4, 8, 70⟩,
  ⟨993, 768, 6, 8, 64⟩,
  ⟨993, 769, 4, 8, 78⟩,
  ⟨993, 800, 4, 8, 72⟩,
  ⟨993, 801, 4, 8, 76⟩,
  ⟨993, 832, 4, 8, 72⟩,
  ⟨993, 833, 4, 8, 76⟩,
  ⟨993, 864, 4, 8, 70⟩,
  ⟨993, 896, 4, 8, 72⟩,
  ⟨993, 897, 4, 8, 76⟩,
  ⟨993, 928, 4, 8, 70⟩,
  ⟨993, 960, 4, 8, 70⟩]

theorem erdos1011PriceS10A4L5Range993Keys : erdos1011PriceS10A4L5Range993Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range993Domain 993 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range993Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range993Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range993 {R J : Nat}
    (hR : 993 ≤ R ∧ R < 994) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range993Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range993Keys erdos1011PriceS10A4L5Range993Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range993
