import CycleQ2Preamble

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 200000

noncomputable section

open HodgeComputer HodgeComputer.CycleQ2 MvPolynomial
open scoped BigOperators

namespace HodgeComputer.CycleQ2

lemma contrib_hExp_2_0 : contrib hExp (S6.mk 0 0 9 6 0 13) 2 = [] := by rfl
lemma contrib_hExp_2_1 : contrib hExp (S6.mk 0 0 9 6 6 7) 2 = [] := by rfl
lemma contrib_hExp_2_2 : contrib hExp (S6.mk 0 0 9 6 12 1) 2 = [] := by rfl
lemma contrib_hExp_2_3 : contrib hExp (S6.mk 0 0 9 12 0 7) 2 = [] := by rfl
lemma contrib_hExp_2_4 : contrib hExp (S6.mk 0 0 9 12 6 1) 2 = [] := by rfl
lemma contrib_hExp_2_5 : contrib hExp (S6.mk 0 0 9 18 0 1) 2 = [] := by rfl
lemma contrib_hExp_2_6 : contrib hExp (S6.mk 0 0 11 6 8 3) 2 = [] := by rfl
lemma contrib_hExp_2_7 : contrib hExp (S6.mk 0 0 11 12 2 3) 2 = [] := by rfl
lemma contrib_hExp_2_8 : contrib hExp (S6.mk 0 0 15 6 0 7) 2 = [(S6.mk 0 0 4 4 0 5, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_9 : contrib hExp (S6.mk 0 0 15 6 6 1) 2 = [] := by rfl
lemma contrib_hExp_2_10 : contrib hExp (S6.mk 0 0 17 6 2 3) 2 = [(S6.mk 0 0 6 4 2 1, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_11 : contrib hExp (S6.mk 0 0 21 6 0 1) 2 = [] := by rfl
lemma contrib_hExp_2_12 : contrib hExp (S6.mk 0 1 12 4 1 10) 2 = [(S6.mk 0 1 1 2 1 8, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_13 : contrib hExp (S6.mk 0 1 14 4 3 6) 2 = [(S6.mk 0 1 3 2 3 4, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_14 : contrib hExp (S6.mk 0 1 16 4 5 2) 2 = [(S6.mk 0 1 5 2 5 0, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_15 : contrib hExp (S6.mk 0 1 18 4 1 4) 2 = [(S6.mk 0 1 7 2 1 2, 7, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_16 : contrib hExp (S6.mk 0 2 11 2 4 9) 2 = [] := by rfl
lemma contrib_hExp_2_17 : contrib hExp (S6.mk 0 2 11 2 10 3) 2 = [] := by rfl
lemma contrib_hExp_2_18 : contrib hExp (S6.mk 0 2 11 8 4 3) 2 = [] := by rfl
lemma contrib_hExp_2_19 : contrib hExp (S6.mk 0 2 13 2 0 11) 2 = [(S6.mk 0 2 2 0 0 9, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_20 : contrib hExp (S6.mk 0 2 15 2 2 7) 2 = [(S6.mk 0 2 4 0 2 5, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_21 : contrib hExp (S6.mk 0 2 17 2 4 3) 2 = [(S6.mk 0 2 6 0 4 1, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_22 : contrib hExp (S6.mk 0 2 19 2 0 5) 2 = [(S6.mk 0 2 8 0 0 3, 8, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_23 : contrib hExp (S6.mk 0 3 10 6 1 8) 2 = [] := by rfl
lemma contrib_hExp_2_24 : contrib hExp (S6.mk 0 3 10 12 1 2) 2 = [] := by rfl
lemma contrib_hExp_2_25 : contrib hExp (S6.mk 0 3 12 6 3 4) 2 = [(S6.mk 0 3 1 4 3 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_26 : contrib hExp (S6.mk 0 3 16 6 1 2) 2 = [(S6.mk 0 3 5 4 1 0, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_27 : contrib hExp (S6.mk 0 4 11 4 6 3) 2 = [] := by rfl
lemma contrib_hExp_2_28 : contrib hExp (S6.mk 0 4 13 4 2 5) 2 = [(S6.mk 0 4 2 2 2 3, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_29 : contrib hExp (S6.mk 0 4 17 4 0 3) 2 = [(S6.mk 0 4 6 2 0 1, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_30 : contrib hExp (S6.mk 0 5 10 2 3 8) 2 = [] := by rfl
lemma contrib_hExp_2_31 : contrib hExp (S6.mk 0 5 12 2 5 4) 2 = [(S6.mk 0 5 1 0 5 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_32 : contrib hExp (S6.mk 0 5 14 2 1 6) 2 = [(S6.mk 0 5 3 0 1 4, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_33 : contrib hExp (S6.mk 0 5 16 2 3 2) 2 = [(S6.mk 0 5 5 0 3 0, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_34 : contrib hExp (S6.mk 0 6 9 6 0 7) 2 = [] := by rfl
lemma contrib_hExp_2_35 : contrib hExp (S6.mk 0 6 9 6 6 1) 2 = [] := by rfl
lemma contrib_hExp_2_36 : contrib hExp (S6.mk 0 6 9 12 0 1) 2 = [] := by rfl
lemma contrib_hExp_2_37 : contrib hExp (S6.mk 0 6 11 6 2 3) 2 = [] := by rfl
lemma contrib_hExp_2_38 : contrib hExp (S6.mk 0 7 10 4 5 2) 2 = [] := by rfl
lemma contrib_hExp_2_39 : contrib hExp (S6.mk 0 7 12 4 1 4) 2 = [(S6.mk 0 7 1 2 1 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_40 : contrib hExp (S6.mk 0 8 11 2 4 3) 2 = [] := by rfl
lemma contrib_hExp_2_41 : contrib hExp (S6.mk 0 8 13 2 0 5) 2 = [(S6.mk 0 8 2 0 0 3, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_42 : contrib hExp (S6.mk 0 12 9 6 0 1) 2 = [] := by rfl
lemma contrib_hExp_2_43 : contrib hExp (S6.mk 1 0 12 7 0 8) 2 = [(S6.mk 1 0 1 5 0 6, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_44 : contrib hExp (S6.mk 1 0 12 7 6 2) 2 = [(S6.mk 1 0 1 5 6 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_45 : contrib hExp (S6.mk 1 0 14 7 2 4) 2 = [(S6.mk 1 0 3 5 2 2, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_46 : contrib hExp (S6.mk 1 0 18 7 0 2) 2 = [(S6.mk 1 0 7 5 0 0, 7, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_47 : contrib hExp (S6.mk 1 1 13 5 5 3) 2 = [(S6.mk 1 1 2 3 5 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_48 : contrib hExp (S6.mk 1 1 15 5 1 5) 2 = [(S6.mk 1 1 4 3 1 3, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_49 : contrib hExp (S6.mk 1 2 12 3 2 8) 2 = [(S6.mk 1 2 1 1 2 6, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_50 : contrib hExp (S6.mk 1 2 12 9 2 2) 2 = [(S6.mk 1 2 1 7 2 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_51 : contrib hExp (S6.mk 1 2 14 3 4 4) 2 = [(S6.mk 1 2 3 1 4 2, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_52 : contrib hExp (S6.mk 1 2 18 3 2 2) 2 = [(S6.mk 1 2 7 1 2 0, 7, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_53 : contrib hExp (S6.mk 1 3 7 1 7 9) 2 = [] := by rfl
lemma contrib_hExp_2_54 : contrib hExp (S6.mk 1 3 7 1 13 3) 2 = [] := by rfl
lemma contrib_hExp_2_55 : contrib hExp (S6.mk 1 3 7 7 7 3) 2 = [] := by rfl
lemma contrib_hExp_2_56 : contrib hExp (S6.mk 1 3 9 1 3 11) 2 = [] := by rfl
lemma contrib_hExp_2_57 : contrib hExp (S6.mk 1 3 9 1 9 5) 2 = [] := by rfl
lemma contrib_hExp_2_58 : contrib hExp (S6.mk 1 3 9 7 3 5) 2 = [] := by rfl
lemma contrib_hExp_2_59 : contrib hExp (S6.mk 1 3 11 1 5 7) 2 = [] := by rfl
lemma contrib_hExp_2_60 : contrib hExp (S6.mk 1 3 11 1 11 1) 2 = [] := by rfl
lemma contrib_hExp_2_61 : contrib hExp (S6.mk 1 3 11 7 5 1) 2 = [] := by rfl
lemma contrib_hExp_2_62 : contrib hExp (S6.mk 1 3 13 1 1 9) 2 = [] := by rfl
lemma contrib_hExp_2_63 : contrib hExp (S6.mk 1 3 13 1 7 3) 2 = [] := by rfl
lemma contrib_hExp_2_64 : contrib hExp (S6.mk 1 3 13 7 1 3) 2 = [(S6.mk 1 3 2 5 1 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_65 : contrib hExp (S6.mk 1 3 15 1 3 5) 2 = [] := by rfl
lemma contrib_hExp_2_66 : contrib hExp (S6.mk 1 3 17 1 5 1) 2 = [] := by rfl
lemma contrib_hExp_2_67 : contrib hExp (S6.mk 1 4 8 5 6 4) 2 = [] := by rfl
lemma contrib_hExp_2_68 : contrib hExp (S6.mk 1 4 10 5 2 6) 2 = [] := by rfl
lemma contrib_hExp_2_69 : contrib hExp (S6.mk 1 4 12 5 4 2) 2 = [(S6.mk 1 4 1 3 4 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_70 : contrib hExp (S6.mk 1 5 7 3 3 9) 2 = [] := by rfl
lemma contrib_hExp_2_71 : contrib hExp (S6.mk 1 5 7 3 9 3) 2 = [] := by rfl
lemma contrib_hExp_2_72 : contrib hExp (S6.mk 1 5 7 9 3 3) 2 = [] := by rfl
lemma contrib_hExp_2_73 : contrib hExp (S6.mk 1 5 9 3 5 5) 2 = [] := by rfl
lemma contrib_hExp_2_74 : contrib hExp (S6.mk 1 5 11 3 1 7) 2 = [] := by rfl
lemma contrib_hExp_2_75 : contrib hExp (S6.mk 1 5 11 3 7 1) 2 = [] := by rfl
lemma contrib_hExp_2_76 : contrib hExp (S6.mk 1 5 11 9 1 1) 2 = [] := by rfl
lemma contrib_hExp_2_77 : contrib hExp (S6.mk 1 5 13 3 3 3) 2 = [(S6.mk 1 5 2 1 3 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_78 : contrib hExp (S6.mk 1 5 17 3 1 1) 2 = [] := by rfl
lemma contrib_hExp_2_79 : contrib hExp (S6.mk 1 6 6 1 6 8) 2 = [] := by rfl
lemma contrib_hExp_2_80 : contrib hExp (S6.mk 1 6 6 1 12 2) 2 = [] := by rfl
lemma contrib_hExp_2_81 : contrib hExp (S6.mk 1 6 6 7 6 2) 2 = [] := by rfl
lemma contrib_hExp_2_82 : contrib hExp (S6.mk 1 6 8 1 2 10) 2 = [] := by rfl
lemma contrib_hExp_2_83 : contrib hExp (S6.mk 1 6 8 1 8 4) 2 = [] := by rfl
lemma contrib_hExp_2_84 : contrib hExp (S6.mk 1 6 8 7 2 4) 2 = [] := by rfl
lemma contrib_hExp_2_85 : contrib hExp (S6.mk 1 6 10 1 4 6) 2 = [] := by rfl
lemma contrib_hExp_2_86 : contrib hExp (S6.mk 1 6 10 1 10 0) 2 = [] := by rfl
lemma contrib_hExp_2_87 : contrib hExp (S6.mk 1 6 10 7 4 0) 2 = [] := by rfl
lemma contrib_hExp_2_88 : contrib hExp (S6.mk 1 6 12 1 6 2) 2 = [] := by rfl
lemma contrib_hExp_2_89 : contrib hExp (S6.mk 1 6 14 1 2 4) 2 = [] := by rfl
lemma contrib_hExp_2_90 : contrib hExp (S6.mk 1 7 7 5 5 3) 2 = [] := by rfl
lemma contrib_hExp_2_91 : contrib hExp (S6.mk 1 7 9 5 1 5) 2 = [] := by rfl
lemma contrib_hExp_2_92 : contrib hExp (S6.mk 1 7 11 5 3 1) 2 = [] := by rfl
lemma contrib_hExp_2_93 : contrib hExp (S6.mk 1 8 6 3 2 8) 2 = [] := by rfl
lemma contrib_hExp_2_94 : contrib hExp (S6.mk 1 8 6 3 8 2) 2 = [] := by rfl
lemma contrib_hExp_2_95 : contrib hExp (S6.mk 1 8 6 9 2 2) 2 = [] := by rfl
lemma contrib_hExp_2_96 : contrib hExp (S6.mk 1 8 8 3 4 4) 2 = [] := by rfl
lemma contrib_hExp_2_97 : contrib hExp (S6.mk 1 8 10 3 6 0) 2 = [] := by rfl
lemma contrib_hExp_2_98 : contrib hExp (S6.mk 1 8 12 3 2 2) 2 = [(S6.mk 1 8 1 1 2 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_99 : contrib hExp (S6.mk 1 9 7 1 1 9) 2 = [] := by rfl
lemma contrib_hExp_2_100 : contrib hExp (S6.mk 1 9 9 1 3 5) 2 = [] := by rfl
lemma contrib_hExp_2_101 : contrib hExp (S6.mk 1 9 11 1 5 1) 2 = [] := by rfl
lemma contrib_hExp_2_102 : contrib hExp (S6.mk 1 9 13 1 1 3) 2 = [] := by rfl
lemma contrib_hExp_2_103 : contrib hExp (S6.mk 1 10 6 5 4 2) 2 = [] := by rfl
lemma contrib_hExp_2_104 : contrib hExp (S6.mk 1 10 10 5 2 0) 2 = [] := by rfl
lemma contrib_hExp_2_105 : contrib hExp (S6.mk 1 11 7 3 3 3) 2 = [] := by rfl
lemma contrib_hExp_2_106 : contrib hExp (S6.mk 1 11 11 3 1 1) 2 = [] := by rfl
lemma contrib_hExp_2_107 : contrib hExp (S6.mk 1 12 8 1 2 4) 2 = [] := by rfl
lemma contrib_hExp_2_108 : contrib hExp (S6.mk 1 14 6 3 2 2) 2 = [] := by rfl
lemma contrib_hExp_2_109 : contrib hExp (S6.mk 2 0 9 2 6 9) 2 = [] := by rfl
lemma contrib_hExp_2_110 : contrib hExp (S6.mk 2 0 9 8 6 3) 2 = [] := by rfl
lemma contrib_hExp_2_111 : contrib hExp (S6.mk 2 0 11 2 2 11) 2 = [] := by rfl
lemma contrib_hExp_2_112 : contrib hExp (S6.mk 2 0 11 8 2 5) 2 = [] := by rfl
lemma contrib_hExp_2_113 : contrib hExp (S6.mk 2 0 13 2 4 7) 2 = [(S6.mk 2 0 2 0 4 5, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_114 : contrib hExp (S6.mk 2 0 13 2 10 1) 2 = [] := by rfl
lemma contrib_hExp_2_115 : contrib hExp (S6.mk 2 0 15 2 6 3) 2 = [(S6.mk 2 0 4 0 6 1, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_116 : contrib hExp (S6.mk 2 0 17 2 2 5) 2 = [(S6.mk 2 0 6 0 2 3, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_117 : contrib hExp (S6.mk 2 1 12 6 1 6) 2 = [(S6.mk 0 0 4 4 0 5, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 0 4 4 0 5, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 1 1 4 1 4, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_118 : contrib hExp (S6.mk 2 1 14 6 3 2) 2 = [(S6.mk 0 0 6 4 2 1, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 0 6 4 2 1, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 1 3 4 3 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_119 : contrib hExp (S6.mk 2 2 9 4 2 9) 2 = [(S6.mk 0 1 1 2 1 8, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 1 2 1 8, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_120 : contrib hExp (S6.mk 2 2 9 4 8 3) 2 = [(S6.mk 0 1 1 2 7 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 1 2 7 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_121 : contrib hExp (S6.mk 2 2 9 10 2 3) 2 = [(S6.mk 0 1 1 8 1 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 1 8 1 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_122 : contrib hExp (S6.mk 2 2 11 4 4 5) 2 = [(S6.mk 0 1 3 2 3 4, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 3 2 3 4, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_123 : contrib hExp (S6.mk 2 2 13 4 6 1) 2 = [(S6.mk 0 1 5 2 5 0, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 5 2 5 0, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_124 : contrib hExp (S6.mk 2 2 15 4 2 3) 2 = [(S6.mk 0 1 7 2 1 2, 7, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 7 2 1 2, 7, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 2 4 2 2 1, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_125 : contrib hExp (S6.mk 2 3 8 2 5 8) 2 = [] := by rfl
lemma contrib_hExp_2_126 : contrib hExp (S6.mk 2 3 8 2 11 2) 2 = [] := by rfl
lemma contrib_hExp_2_127 : contrib hExp (S6.mk 2 3 8 8 5 2) 2 = [] := by rfl
lemma contrib_hExp_2_128 : contrib hExp (S6.mk 2 3 10 2 1 10) 2 = [(S6.mk 0 2 2 0 0 9, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 2 0 0 9, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_129 : contrib hExp (S6.mk 2 3 10 2 7 4) 2 = [(S6.mk 0 2 2 0 6 3, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 2 0 6 3, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_130 : contrib hExp (S6.mk 2 3 12 2 3 6) 2 = [(S6.mk 0 2 4 0 2 5, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 4 0 2 5, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 1 0 3 4, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_131 : contrib hExp (S6.mk 2 3 14 2 5 2) 2 = [(S6.mk 0 2 6 0 4 1, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 6 0 4 1, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 3 0 5 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_132 : contrib hExp (S6.mk 2 3 16 2 1 4) 2 = [(S6.mk 0 2 8 0 0 3, 8, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 8 0 0 3, 8, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 5 0 1 2, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_133 : contrib hExp (S6.mk 2 4 7 6 2 7) 2 = [] := by rfl
lemma contrib_hExp_2_134 : contrib hExp (S6.mk 2 4 7 6 8 1) 2 = [] := by rfl
lemma contrib_hExp_2_135 : contrib hExp (S6.mk 2 4 9 6 4 3) 2 = [(S6.mk 0 3 1 4 3 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 3 1 4 3 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_136 : contrib hExp (S6.mk 2 4 13 6 2 1) 2 = [(S6.mk 0 3 5 4 1 0, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 3 5 4 1 0, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_137 : contrib hExp (S6.mk 2 5 8 4 7 2) 2 = [] := by rfl
lemma contrib_hExp_2_138 : contrib hExp (S6.mk 2 5 14 4 1 2) 2 = [(S6.mk 0 4 6 2 0 1, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 4 6 2 0 1, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 5 3 2 1 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_139 : contrib hExp (S6.mk 2 6 7 2 10 1) 2 = [] := by rfl
lemma contrib_hExp_2_140 : contrib hExp (S6.mk 2 6 7 8 4 1) 2 = [] := by rfl
lemma contrib_hExp_2_141 : contrib hExp (S6.mk 2 6 9 2 6 3) 2 = [(S6.mk 0 5 1 0 5 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 5 1 0 5 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_142 : contrib hExp (S6.mk 2 6 11 2 2 5) 2 = [(S6.mk 0 5 3 0 1 4, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 5 3 0 1 4, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_143 : contrib hExp (S6.mk 2 6 13 2 4 1) 2 = [(S6.mk 0 5 5 0 3 0, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 5 5 0 3 0, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_144 : contrib hExp (S6.mk 2 7 6 6 1 6) 2 = [] := by rfl
lemma contrib_hExp_2_145 : contrib hExp (S6.mk 2 7 6 6 7 0) 2 = [] := by rfl
lemma contrib_hExp_2_146 : contrib hExp (S6.mk 2 7 6 12 1 0) 2 = [] := by rfl
lemma contrib_hExp_2_147 : contrib hExp (S6.mk 2 7 8 6 3 2) 2 = [] := by rfl
lemma contrib_hExp_2_148 : contrib hExp (S6.mk 2 9 6 2 3 6) 2 = [] := by rfl
lemma contrib_hExp_2_149 : contrib hExp (S6.mk 2 9 6 2 9 0) 2 = [] := by rfl
lemma contrib_hExp_2_150 : contrib hExp (S6.mk 2 9 6 8 3 0) 2 = [] := by rfl
lemma contrib_hExp_2_151 : contrib hExp (S6.mk 2 9 8 2 5 2) 2 = [] := by rfl
lemma contrib_hExp_2_152 : contrib hExp (S6.mk 2 9 12 2 3 0) 2 = [] := by rfl
lemma contrib_hExp_2_153 : contrib hExp (S6.mk 2 10 7 6 2 1) 2 = [] := by rfl
lemma contrib_hExp_2_154 : contrib hExp (S6.mk 2 11 6 4 5 0) 2 = [] := by rfl
lemma contrib_hExp_2_155 : contrib hExp (S6.mk 2 11 8 4 1 2) 2 = [] := by rfl
lemma contrib_hExp_2_156 : contrib hExp (S6.mk 2 12 7 2 4 1) 2 = [] := by rfl
lemma contrib_hExp_2_157 : contrib hExp (S6.mk 2 15 6 2 3 0) 2 = [] := by rfl
lemma contrib_hExp_2_158 : contrib hExp (S6.mk 3 0 12 3 6 4) 2 = [(S6.mk 3 0 1 1 6 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_159 : contrib hExp (S6.mk 3 1 9 1 1 13) 2 = [] := by rfl
lemma contrib_hExp_2_160 : contrib hExp (S6.mk 3 1 9 1 7 7) 2 = [] := by rfl
lemma contrib_hExp_2_161 : contrib hExp (S6.mk 3 1 9 1 13 1) 2 = [] := by rfl
lemma contrib_hExp_2_162 : contrib hExp (S6.mk 3 1 9 7 1 7) 2 = [(S6.mk 1 0 1 5 0 6, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 0 1 5 0 6, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_163 : contrib hExp (S6.mk 3 1 9 7 7 1) 2 = [(S6.mk 1 0 1 5 6 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 0 1 5 6 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_164 : contrib hExp (S6.mk 3 1 9 13 1 1) 2 = [(S6.mk 1 0 1 11 0 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 0 1 11 0 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_165 : contrib hExp (S6.mk 3 1 15 1 7 1) 2 = [] := by rfl
lemma contrib_hExp_2_166 : contrib hExp (S6.mk 3 3 11 3 5 3) 2 = [(S6.mk 1 2 3 1 4 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 2 3 1 4 2, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_167 : contrib hExp (S6.mk 3 3 15 3 3 1) 2 = [(S6.mk 1 2 7 1 2 0, 7, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 2 7 1 2 0, 7, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_168 : contrib hExp (S6.mk 4 0 9 4 6 5) 2 = [] := by rfl
lemma contrib_hExp_2_169 : contrib hExp (S6.mk 4 0 11 4 2 7) 2 = [] := by rfl
lemma contrib_hExp_2_170 : contrib hExp (S6.mk 4 0 11 4 8 1) 2 = [] := by rfl
lemma contrib_hExp_2_171 : contrib hExp (S6.mk 4 0 11 10 2 1) 2 = [] := by rfl
lemma contrib_hExp_2_172 : contrib hExp (S6.mk 4 0 17 4 2 1) 2 = [] := by rfl
lemma contrib_hExp_2_173 : contrib hExp (S6.mk 4 1 6 2 7 8) 2 = [] := by rfl
lemma contrib_hExp_2_174 : contrib hExp (S6.mk 4 1 6 2 13 2) 2 = [] := by rfl
lemma contrib_hExp_2_175 : contrib hExp (S6.mk 4 1 6 8 7 2) 2 = [] := by rfl
lemma contrib_hExp_2_176 : contrib hExp (S6.mk 4 1 8 2 3 10) 2 = [] := by rfl
lemma contrib_hExp_2_177 : contrib hExp (S6.mk 4 1 8 2 9 4) 2 = [] := by rfl
lemma contrib_hExp_2_178 : contrib hExp (S6.mk 4 1 8 8 3 4) 2 = [] := by rfl
lemma contrib_hExp_2_179 : contrib hExp (S6.mk 4 1 10 2 5 6) 2 = [(S6.mk 2 0 2 0 4 5, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 0 2 0 4 5, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_180 : contrib hExp (S6.mk 4 1 10 2 11 0) 2 = [] := by rfl
lemma contrib_hExp_2_181 : contrib hExp (S6.mk 4 1 10 8 5 0) 2 = [] := by rfl
lemma contrib_hExp_2_182 : contrib hExp (S6.mk 4 1 12 2 7 2) 2 = [(S6.mk 2 0 4 0 6 1, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 0 4 0 6 1, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 1 0 7 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_183 : contrib hExp (S6.mk 4 1 14 2 3 4) 2 = [(S6.mk 2 0 6 0 2 3, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 0 6 0 2 3, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 3 0 3 2, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_184 : contrib hExp (S6.mk 4 1 16 2 5 0) 2 = [] := by rfl
lemma contrib_hExp_2_185 : contrib hExp (S6.mk 4 1 18 2 1 2) 2 = [(S6.mk 2 0 10 0 0 1, 10, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 0 10 0 0 1, 10, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 7 0 1 0, 7, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_186 : contrib hExp (S6.mk 4 2 7 0 6 9) 2 = [] := by rfl
lemma contrib_hExp_2_187 : contrib hExp (S6.mk 4 2 7 0 12 3) 2 = [] := by rfl
lemma contrib_hExp_2_188 : contrib hExp (S6.mk 4 2 7 6 6 3) 2 = [(S6.mk 0 0 2 4 4 3, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_189 : contrib hExp (S6.mk 4 2 9 0 2 11) 2 = [] := by rfl
lemma contrib_hExp_2_190 : contrib hExp (S6.mk 4 2 9 0 8 5) 2 = [] := by rfl
lemma contrib_hExp_2_191 : contrib hExp (S6.mk 4 2 9 6 2 5) 2 = [(S6.mk 0 0 4 4 0 5, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 1 1 4 1 4, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 1 1 4 1 4, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_192 : contrib hExp (S6.mk 4 2 11 0 4 7) 2 = [] := by rfl
lemma contrib_hExp_2_193 : contrib hExp (S6.mk 4 2 11 0 10 1) 2 = [] := by rfl
lemma contrib_hExp_2_194 : contrib hExp (S6.mk 4 2 11 6 4 1) 2 = [(S6.mk 0 0 6 4 2 1, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 1 3 4 3 0, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 1 3 4 3 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_195 : contrib hExp (S6.mk 4 2 13 0 6 3) 2 = [] := by rfl
lemma contrib_hExp_2_196 : contrib hExp (S6.mk 4 2 15 0 2 5) 2 = [] := by rfl
lemma contrib_hExp_2_197 : contrib hExp (S6.mk 4 2 17 0 4 1) 2 = [] := by rfl
lemma contrib_hExp_2_198 : contrib hExp (S6.mk 4 3 6 4 3 8) 2 = [(S6.mk 0 1 1 2 1 8, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_199 : contrib hExp (S6.mk 4 3 6 4 9 2) 2 = [(S6.mk 0 1 1 2 7 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_200 : contrib hExp (S6.mk 4 3 6 10 3 2) 2 = [(S6.mk 0 1 1 8 1 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_201 : contrib hExp (S6.mk 4 3 8 4 5 4) 2 = [(S6.mk 0 1 3 2 3 4, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_202 : contrib hExp (S6.mk 4 3 10 4 7 0) 2 = [(S6.mk 0 1 5 2 5 0, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_203 : contrib hExp (S6.mk 4 3 12 4 3 2) 2 = [(S6.mk 0 1 7 2 1 2, 7, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 2 4 2 2 1, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 2 4 2 2 1, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 3 1 2 3 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_204 : contrib hExp (S6.mk 4 4 7 2 2 9) 2 = [(S6.mk 0 2 2 0 0 9, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_205 : contrib hExp (S6.mk 4 4 7 2 8 3) 2 = [(S6.mk 0 2 2 0 6 3, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_206 : contrib hExp (S6.mk 4 4 7 8 2 3) 2 = [(S6.mk 0 2 2 6 0 3, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_207 : contrib hExp (S6.mk 4 4 9 2 4 5) 2 = [(S6.mk 0 2 4 0 2 5, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 1 0 3 4, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 1 0 3 4, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_208 : contrib hExp (S6.mk 4 4 11 2 6 1) 2 = [(S6.mk 0 2 6 0 4 1, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 3 0 5 0, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 3 0 5 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_209 : contrib hExp (S6.mk 4 4 13 2 2 3) 2 = [(S6.mk 0 2 8 0 0 3, 8, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 5 0 1 2, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 5 0 1 2, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 4 2 0 2 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_210 : contrib hExp (S6.mk 4 5 6 0 5 8) 2 = [] := by rfl
lemma contrib_hExp_2_211 : contrib hExp (S6.mk 4 5 6 0 11 2) 2 = [] := by rfl
lemma contrib_hExp_2_212 : contrib hExp (S6.mk 4 5 6 6 5 2) 2 = [(S6.mk 0 3 1 4 3 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_213 : contrib hExp (S6.mk 4 5 8 0 1 10) 2 = [] := by rfl
lemma contrib_hExp_2_214 : contrib hExp (S6.mk 4 5 8 0 7 4) 2 = [] := by rfl
lemma contrib_hExp_2_215 : contrib hExp (S6.mk 4 5 8 6 1 4) 2 = [] := by rfl
lemma contrib_hExp_2_216 : contrib hExp (S6.mk 4 5 10 0 3 6) 2 = [] := by rfl
lemma contrib_hExp_2_217 : contrib hExp (S6.mk 4 5 10 0 9 0) 2 = [] := by rfl
lemma contrib_hExp_2_218 : contrib hExp (S6.mk 4 5 10 6 3 0) 2 = [(S6.mk 0 3 5 4 1 0, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_219 : contrib hExp (S6.mk 4 5 12 0 5 2) 2 = [] := by rfl
lemma contrib_hExp_2_220 : contrib hExp (S6.mk 4 5 14 0 1 4) 2 = [] := by rfl
lemma contrib_hExp_2_221 : contrib hExp (S6.mk 4 5 16 0 3 0) 2 = [] := by rfl
lemma contrib_hExp_2_222 : contrib hExp (S6.mk 4 6 7 4 4 3) 2 = [(S6.mk 0 4 2 2 2 3, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_223 : contrib hExp (S6.mk 4 6 9 4 0 5) 2 = [] := by rfl
lemma contrib_hExp_2_224 : contrib hExp (S6.mk 4 6 11 4 2 1) 2 = [(S6.mk 0 4 6 2 0 1, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 5 3 2 1 0, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 5 3 2 1 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_225 : contrib hExp (S6.mk 4 7 6 2 1 8) 2 = [] := by rfl
lemma contrib_hExp_2_226 : contrib hExp (S6.mk 4 7 6 2 7 2) 2 = [(S6.mk 0 5 1 0 5 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_227 : contrib hExp (S6.mk 4 7 6 8 1 2) 2 = [] := by rfl
lemma contrib_hExp_2_228 : contrib hExp (S6.mk 4 7 8 2 3 4) 2 = [(S6.mk 0 5 3 0 1 4, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_229 : contrib hExp (S6.mk 4 7 10 2 5 0) 2 = [(S6.mk 0 5 5 0 3 0, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_230 : contrib hExp (S6.mk 4 7 12 2 1 2) 2 = [(S6.mk 2 6 4 0 0 1, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 6 4 0 0 1, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 7 1 0 1 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_231 : contrib hExp (S6.mk 4 8 7 0 6 3) 2 = [] := by rfl
lemma contrib_hExp_2_232 : contrib hExp (S6.mk 4 8 7 6 0 3) 2 = [] := by rfl
lemma contrib_hExp_2_233 : contrib hExp (S6.mk 4 8 9 0 2 5) 2 = [] := by rfl
lemma contrib_hExp_2_234 : contrib hExp (S6.mk 4 8 11 0 4 1) 2 = [] := by rfl
lemma contrib_hExp_2_235 : contrib hExp (S6.mk 4 8 13 0 0 3) 2 = [] := by rfl
lemma contrib_hExp_2_236 : contrib hExp (S6.mk 4 9 6 4 3 2) 2 = [(S6.mk 0 7 1 2 1 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_237 : contrib hExp (S6.mk 4 9 10 4 1 0) 2 = [] := by rfl
lemma contrib_hExp_2_238 : contrib hExp (S6.mk 4 10 7 2 2 3) 2 = [(S6.mk 0 8 2 0 0 3, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_239 : contrib hExp (S6.mk 4 10 11 2 0 1) 2 = [] := by rfl
lemma contrib_hExp_2_240 : contrib hExp (S6.mk 4 11 6 0 5 2) 2 = [] := by rfl
lemma contrib_hExp_2_241 : contrib hExp (S6.mk 4 11 8 0 1 4) 2 = [] := by rfl
lemma contrib_hExp_2_242 : contrib hExp (S6.mk 4 11 10 0 3 0) 2 = [] := by rfl
lemma contrib_hExp_2_243 : contrib hExp (S6.mk 4 13 6 2 1 2) 2 = [] := by rfl
lemma contrib_hExp_2_244 : contrib hExp (S6.mk 4 14 7 0 0 3) 2 = [] := by rfl
lemma contrib_hExp_2_245 : contrib hExp (S6.mk 5 0 10 5 4 4) 2 = [(S6.mk 0 0 2 4 4 3, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 0 2 4 4 3, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_246 : contrib hExp (S6.mk 5 0 12 5 0 6) 2 = [(S6.mk 0 0 4 4 0 5, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 0 4 4 0 5, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 0 1 3 0 4, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_247 : contrib hExp (S6.mk 5 0 14 5 2 2) 2 = [(S6.mk 0 0 6 4 2 1, 6, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 0 6 4 2 1, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 0 3 3 2 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_248 : contrib hExp (S6.mk 5 1 7 3 5 7) 2 = [] := by rfl
lemma contrib_hExp_2_249 : contrib hExp (S6.mk 5 1 7 3 11 1) 2 = [] := by rfl
lemma contrib_hExp_2_250 : contrib hExp (S6.mk 5 1 7 9 5 1) 2 = [] := by rfl
lemma contrib_hExp_2_251 : contrib hExp (S6.mk 5 1 9 3 1 9) 2 = [(S6.mk 0 1 1 2 1 8, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 1 1 0 8, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 1 2 1 8, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 1 1 0 8, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_252 : contrib hExp (S6.mk 5 1 9 3 7 3) 2 = [(S6.mk 0 1 1 2 7 2, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 1 1 6 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 1 2 7 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 1 1 6 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_253 : contrib hExp (S6.mk 5 1 9 9 1 3) 2 = [(S6.mk 0 1 1 8 1 2, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 1 7 0 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 1 8 1 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 1 7 0 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_254 : contrib hExp (S6.mk 5 1 11 3 3 5) 2 = [(S6.mk 0 1 3 2 3 4, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 3 1 2 4, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 3 2 3 4, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 3 1 2 4, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_255 : contrib hExp (S6.mk 5 1 13 3 5 1) 2 = [(S6.mk 0 1 5 2 5 0, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 5 1 4 0, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 5 2 5 0, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 5 1 4 0, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_256 : contrib hExp (S6.mk 5 1 15 3 1 3) 2 = [(S6.mk 0 1 7 2 1 2, 7, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 7 1 0 2, 7, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 7 2 1 2, 7, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 7 1 0 2, 7, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 5 1 4 1 1 1, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_257 : contrib hExp (S6.mk 5 2 6 7 2 6) 2 = [(S6.mk 1 0 1 5 0 6, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_258 : contrib hExp (S6.mk 5 2 6 13 2 0) 2 = [(S6.mk 1 0 1 11 0 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_259 : contrib hExp (S6.mk 5 2 8 1 4 8) 2 = [] := by rfl
lemma contrib_hExp_2_260 : contrib hExp (S6.mk 5 2 8 1 10 2) 2 = [] := by rfl
lemma contrib_hExp_2_261 : contrib hExp (S6.mk 5 2 8 7 4 2) 2 = [(S6.mk 1 0 3 5 2 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_262 : contrib hExp (S6.mk 5 2 10 1 0 10) 2 = [(S6.mk 0 2 2 0 0 9, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 2 0 0 9, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_263 : contrib hExp (S6.mk 5 2 10 1 6 4) 2 = [(S6.mk 0 2 2 0 6 3, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 2 0 6 3, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_264 : contrib hExp (S6.mk 5 2 10 7 0 4) 2 = [(S6.mk 0 2 2 6 0 3, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 2 6 0 3, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_265 : contrib hExp (S6.mk 5 2 12 1 2 6) 2 = [(S6.mk 0 2 4 0 2 5, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 4 0 2 5, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_266 : contrib hExp (S6.mk 5 2 12 7 2 0) 2 = [(S6.mk 1 0 7 5 0 0, 7, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_267 : contrib hExp (S6.mk 5 2 14 1 4 2) 2 = [(S6.mk 0 2 6 0 4 1, 6, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 6 0 4 1, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_268 : contrib hExp (S6.mk 5 2 16 1 0 4) 2 = [(S6.mk 0 2 8 0 0 3, 8, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 8 0 0 3, 8, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_269 : contrib hExp (S6.mk 5 3 7 5 1 7) 2 = [] := by rfl
lemma contrib_hExp_2_270 : contrib hExp (S6.mk 5 3 7 5 7 1) 2 = [(S6.mk 1 1 2 3 5 1, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_271 : contrib hExp (S6.mk 5 3 7 11 1 1) 2 = [] := by rfl
lemma contrib_hExp_2_272 : contrib hExp (S6.mk 5 3 9 5 3 3) 2 = [(S6.mk 0 3 1 4 3 2, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 1 4 3 1 3, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 3 2 1 3 2 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 3 1 4 3 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 2 1 3 2 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_273 : contrib hExp (S6.mk 5 3 13 5 1 1) 2 = [(S6.mk 0 3 5 4 1 0, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 3 2 5 3 0 0, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 3 5 4 1 0, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 2 5 3 0 0, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_274 : contrib hExp (S6.mk 5 4 6 3 4 6) 2 = [(S6.mk 1 2 1 1 2 6, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_275 : contrib hExp (S6.mk 5 4 6 3 10 0) 2 = [(S6.mk 1 2 1 1 8 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_276 : contrib hExp (S6.mk 5 4 6 9 4 0) 2 = [(S6.mk 1 2 1 7 2 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_277 : contrib hExp (S6.mk 5 4 8 3 6 2) 2 = [(S6.mk 1 2 3 1 4 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_278 : contrib hExp (S6.mk 5 4 10 3 2 4) 2 = [(S6.mk 0 4 2 2 2 3, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 2 5 1 0 4, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 3 3 2 1 1 3, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 4 2 2 2 3, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 3 2 1 1 3, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_279 : contrib hExp (S6.mk 5 4 12 3 4 0) 2 = [(S6.mk 1 2 7 1 2 0, 7, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_280 : contrib hExp (S6.mk 5 4 14 3 0 2) 2 = [(S6.mk 0 4 6 2 0 1, 6, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 4 6 2 0 1, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 4 3 1 0 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_281 : contrib hExp (S6.mk 5 5 7 1 3 7) 2 = [] := by rfl
lemma contrib_hExp_2_282 : contrib hExp (S6.mk 5 5 7 1 9 1) 2 = [] := by rfl
lemma contrib_hExp_2_283 : contrib hExp (S6.mk 5 5 7 7 3 1) 2 = [(S6.mk 1 3 2 5 1 1, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_284 : contrib hExp (S6.mk 5 5 9 1 5 3) 2 = [(S6.mk 0 5 1 0 5 2, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 5 1 0 5 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_285 : contrib hExp (S6.mk 5 5 11 1 1 5) 2 = [(S6.mk 0 5 3 0 1 4, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 5 3 0 1 4, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_286 : contrib hExp (S6.mk 5 5 13 1 3 1) 2 = [(S6.mk 0 5 5 0 3 0, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 5 5 0 3 0, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_287 : contrib hExp (S6.mk 5 6 6 5 0 6) 2 = [] := by rfl
lemma contrib_hExp_2_288 : contrib hExp (S6.mk 5 6 6 5 6 0) 2 = [(S6.mk 1 4 1 3 4 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_289 : contrib hExp (S6.mk 5 6 8 5 2 2) 2 = [(S6.mk 1 4 3 3 0 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_290 : contrib hExp (S6.mk 5 6 12 5 0 0) 2 = [] := by rfl
lemma contrib_hExp_2_291 : contrib hExp (S6.mk 5 7 7 3 5 1) 2 = [(S6.mk 1 5 2 1 3 1, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_292 : contrib hExp (S6.mk 5 7 9 3 1 3) 2 = [(S6.mk 0 7 1 2 1 2, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 3 6 1 1 0 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 7 1 2 1 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 6 1 1 0 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_293 : contrib hExp (S6.mk 5 8 6 1 2 6) 2 = [] := by rfl
lemma contrib_hExp_2_294 : contrib hExp (S6.mk 5 8 6 1 8 0) 2 = [] := by rfl
lemma contrib_hExp_2_295 : contrib hExp (S6.mk 5 8 6 7 2 0) 2 = [(S6.mk 1 6 1 5 0 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_296 : contrib hExp (S6.mk 5 8 8 1 4 2) 2 = [] := by rfl
lemma contrib_hExp_2_297 : contrib hExp (S6.mk 5 8 12 1 2 0) 2 = [] := by rfl
lemma contrib_hExp_2_298 : contrib hExp (S6.mk 5 9 7 5 1 1) 2 = [] := by rfl
lemma contrib_hExp_2_299 : contrib hExp (S6.mk 5 10 6 3 4 0) 2 = [(S6.mk 1 8 1 1 2 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_300 : contrib hExp (S6.mk 5 10 8 3 0 2) 2 = [] := by rfl
lemma contrib_hExp_2_301 : contrib hExp (S6.mk 5 11 7 1 3 1) 2 = [] := by rfl
lemma contrib_hExp_2_302 : contrib hExp (S6.mk 5 14 6 1 2 0) 2 = [] := by rfl
lemma contrib_hExp_2_303 : contrib hExp (S6.mk 6 0 7 0 4 11) 2 = [] := by rfl
lemma contrib_hExp_2_304 : contrib hExp (S6.mk 6 0 7 0 10 5) 2 = [] := by rfl
lemma contrib_hExp_2_305 : contrib hExp (S6.mk 6 0 7 6 4 5) 2 = [] := by rfl
lemma contrib_hExp_2_306 : contrib hExp (S6.mk 6 0 9 0 0 13) 2 = [] := by rfl
lemma contrib_hExp_2_307 : contrib hExp (S6.mk 6 0 9 0 6 7) 2 = [] := by rfl
lemma contrib_hExp_2_308 : contrib hExp (S6.mk 6 0 9 0 12 1) 2 = [] := by rfl
lemma contrib_hExp_2_309 : contrib hExp (S6.mk 6 0 9 6 0 7) 2 = [(S6.mk 1 0 1 5 0 6, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 0 1 5 0 6, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_310 : contrib hExp (S6.mk 6 0 9 6 6 1) 2 = [(S6.mk 1 0 1 5 6 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 0 1 5 6 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_311 : contrib hExp (S6.mk 6 0 9 12 0 1) 2 = [(S6.mk 1 0 1 11 0 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 0 1 11 0 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_312 : contrib hExp (S6.mk 6 0 11 0 2 9) 2 = [] := by rfl
lemma contrib_hExp_2_313 : contrib hExp (S6.mk 6 0 11 0 8 3) 2 = [] := by rfl
lemma contrib_hExp_2_314 : contrib hExp (S6.mk 6 0 11 6 2 3) 2 = [(S6.mk 1 0 3 5 2 2, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 0 3 5 2 2, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_315 : contrib hExp (S6.mk 6 0 13 0 4 5) 2 = [] := by rfl
lemma contrib_hExp_2_316 : contrib hExp (S6.mk 6 0 15 0 0 7) 2 = [] := by rfl
lemma contrib_hExp_2_317 : contrib hExp (S6.mk 6 0 15 0 6 1) 2 = [] := by rfl
lemma contrib_hExp_2_318 : contrib hExp (S6.mk 6 0 15 6 0 1) 2 = [(S6.mk 1 0 7 5 0 0, 7, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 0 7 5 0 0, 7, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_319 : contrib hExp (S6.mk 6 0 17 0 2 3) 2 = [] := by rfl
lemma contrib_hExp_2_320 : contrib hExp (S6.mk 6 0 21 0 0 1) 2 = [] := by rfl
lemma contrib_hExp_2_321 : contrib hExp (S6.mk 6 1 6 4 7 4) 2 = [] := by rfl
lemma contrib_hExp_2_322 : contrib hExp (S6.mk 6 1 8 4 3 6) 2 = [] := by rfl
lemma contrib_hExp_2_323 : contrib hExp (S6.mk 6 1 8 4 9 0) 2 = [] := by rfl
lemma contrib_hExp_2_324 : contrib hExp (S6.mk 6 1 8 10 3 0) 2 = [] := by rfl
lemma contrib_hExp_2_325 : contrib hExp (S6.mk 6 1 10 4 5 2) 2 = [(S6.mk 1 1 2 3 5 1, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 4 0 2 2 4 1, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 1 2 3 5 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 0 2 2 4 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_326 : contrib hExp (S6.mk 6 1 12 4 1 4) 2 = [(S6.mk 1 1 4 3 1 3, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 4 0 4 2 0 3, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 1 4 3 1 3, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 0 4 2 0 3, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 6 1 1 2 1 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_327 : contrib hExp (S6.mk 6 1 14 4 3 0) 2 = [] := by rfl
lemma contrib_hExp_2_328 : contrib hExp (S6.mk 6 2 9 2 2 7) 2 = [(S6.mk 1 2 1 1 2 6, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 0 4 0 0 7, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 1 0 1 6, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 2 1 1 2 6, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 1 0 1 6, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_329 : contrib hExp (S6.mk 6 2 9 2 8 1) 2 = [(S6.mk 1 2 1 1 8 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 0 4 0 6 1, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 1 0 7 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 2 1 1 8 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 1 0 7 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_330 : contrib hExp (S6.mk 6 2 9 8 2 1) 2 = [(S6.mk 1 2 1 7 2 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 0 4 6 0 1, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 1 6 1 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 2 1 7 2 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 1 6 1 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_331 : contrib hExp (S6.mk 6 2 15 2 2 1) 2 = [(S6.mk 1 2 7 1 2 0, 7, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 0 10 0 0 1, 10, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 7 0 1 0, 7, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 2 7 1 2 0, 7, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 7 0 1 0, 7, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_332 : contrib hExp (S6.mk 6 3 10 0 1 8) 2 = [] := by rfl
lemma contrib_hExp_2_333 : contrib hExp (S6.mk 6 3 10 6 1 2) 2 = [(S6.mk 1 3 2 5 1 1, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 4 2 2 4 0 1, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 3 2 5 1 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 2 2 4 0 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_334 : contrib hExp (S6.mk 6 3 16 0 1 2) 2 = [] := by rfl
lemma contrib_hExp_2_335 : contrib hExp (S6.mk 6 4 11 4 0 3) 2 = [(S6.mk 1 4 3 3 0 2, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 4 3 3 0 2, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_336 : contrib hExp (S6.mk 6 5 8 2 1 6) 2 = [] := by rfl
lemma contrib_hExp_2_337 : contrib hExp (S6.mk 6 5 8 8 1 0) 2 = [] := by rfl
lemma contrib_hExp_2_338 : contrib hExp (S6.mk 6 5 14 2 1 0) 2 = [] := by rfl
lemma contrib_hExp_2_339 : contrib hExp (S6.mk 6 6 9 0 0 7) 2 = [] := by rfl
lemma contrib_hExp_2_340 : contrib hExp (S6.mk 6 6 9 6 0 1) 2 = [(S6.mk 1 6 1 5 0 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 6 1 5 0 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_341 : contrib hExp (S6.mk 6 8 9 2 2 1) 2 = [(S6.mk 1 8 1 1 2 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 6 4 0 0 1, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 7 1 0 1 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 8 1 1 2 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 7 1 0 1 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_342 : contrib hExp (S6.mk 7 0 6 1 6 8) 2 = [] := by rfl
lemma contrib_hExp_2_343 : contrib hExp (S6.mk 7 0 6 1 12 2) 2 = [] := by rfl
lemma contrib_hExp_2_344 : contrib hExp (S6.mk 7 0 6 7 6 2) 2 = [] := by rfl
lemma contrib_hExp_2_345 : contrib hExp (S6.mk 7 0 8 1 2 10) 2 = [] := by rfl
lemma contrib_hExp_2_346 : contrib hExp (S6.mk 7 0 8 1 8 4) 2 = [] := by rfl
lemma contrib_hExp_2_347 : contrib hExp (S6.mk 7 0 8 7 2 4) 2 = [] := by rfl
lemma contrib_hExp_2_348 : contrib hExp (S6.mk 7 0 10 1 4 6) 2 = [(S6.mk 2 0 2 0 4 5, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 0 2 0 4 5, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_349 : contrib hExp (S6.mk 7 0 10 1 10 0) 2 = [] := by rfl
lemma contrib_hExp_2_350 : contrib hExp (S6.mk 7 0 10 7 4 0) 2 = [] := by rfl
lemma contrib_hExp_2_351 : contrib hExp (S6.mk 7 0 12 1 0 8) 2 = [(S6.mk 2 0 4 0 0 7, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 0 4 0 0 7, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_352 : contrib hExp (S6.mk 7 0 12 1 6 2) 2 = [(S6.mk 2 0 4 0 6 1, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 0 4 0 6 1, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_353 : contrib hExp (S6.mk 7 0 12 7 0 2) 2 = [(S6.mk 2 0 4 6 0 1, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 0 4 6 0 1, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 7 0 1 5 0 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_354 : contrib hExp (S6.mk 7 0 14 1 2 4) 2 = [(S6.mk 2 0 6 0 2 3, 6, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 0 6 0 2 3, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_355 : contrib hExp (S6.mk 7 0 16 1 4 0) 2 = [] := by rfl
lemma contrib_hExp_2_356 : contrib hExp (S6.mk 7 1 9 5 1 5) 2 = [(S6.mk 0 0 4 4 0 5, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 1 1 4 1 4, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 0 4 4 0 5, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 0 1 3 0 4, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 1 1 4 1 4, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 0 1 3 0 4, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_357 : contrib hExp (S6.mk 7 1 11 5 3 1) 2 = [(S6.mk 0 0 6 4 2 1, 6, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 1 3 4 3 0, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 0 6 4 2 1, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 0 3 3 2 0, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 1 3 4 3 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 0 3 3 2 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_358 : contrib hExp (S6.mk 7 2 6 3 2 8) 2 = [(S6.mk 0 1 1 2 1 8, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 1 2 1 8, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 1 1 0 8, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_359 : contrib hExp (S6.mk 7 2 6 3 8 2) 2 = [(S6.mk 0 1 1 2 7 2, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 1 2 7 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 1 1 6 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_360 : contrib hExp (S6.mk 7 2 6 9 2 2) 2 = [(S6.mk 0 1 1 8 1 2, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 1 8 1 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 1 7 0 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_361 : contrib hExp (S6.mk 7 2 8 3 4 4) 2 = [(S6.mk 0 1 3 2 3 4, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 3 2 3 4, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 3 1 2 4, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_362 : contrib hExp (S6.mk 7 2 10 3 6 0) 2 = [(S6.mk 0 1 5 2 5 0, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 5 2 5 0, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 5 1 4 0, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_363 : contrib hExp (S6.mk 7 2 12 3 2 2) 2 = [(S6.mk 0 1 7 2 1 2, 7, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 2 4 2 2 1, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 7 2 1 2, 7, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 7 1 0 2, 7, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 5 1 4 1 1 1, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 2 4 2 2 1, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 1 4 1 1 1, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 7 2 1 1 2 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_364 : contrib hExp (S6.mk 7 3 7 1 1 9) 2 = [(S6.mk 0 2 2 0 0 9, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 2 0 0 9, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_365 : contrib hExp (S6.mk 7 3 9 1 3 5) 2 = [(S6.mk 0 2 4 0 2 5, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 1 0 3 4, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 4 0 2 5, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 1 0 3 4, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_366 : contrib hExp (S6.mk 7 3 11 1 5 1) 2 = [(S6.mk 0 2 6 0 4 1, 6, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 3 0 5 0, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 6 0 4 1, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 3 0 5 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_367 : contrib hExp (S6.mk 7 3 13 1 1 3) 2 = [(S6.mk 0 2 8 0 0 3, 8, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 5 0 1 2, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 8 0 0 3, 8, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 5 0 1 2, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_368 : contrib hExp (S6.mk 7 4 6 5 4 2) 2 = [(S6.mk 0 3 1 4 3 2, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 0 3 1 4 3 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 2 1 3 2 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_369 : contrib hExp (S6.mk 7 4 10 5 2 0) 2 = [(S6.mk 0 3 5 4 1 0, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 0 3 5 4 1 0, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 2 5 3 0 0, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_370 : contrib hExp (S6.mk 7 5 11 3 1 1) 2 = [(S6.mk 0 4 6 2 0 1, 6, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 5 3 2 1 0, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 4 6 2 0 1, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 4 3 1 0 0, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 5 3 2 1 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 4 3 1 0 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_371 : contrib hExp (S6.mk 7 6 6 1 6 2) 2 = [(S6.mk 0 5 1 0 5 2, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 0 5 1 0 5 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_372 : contrib hExp (S6.mk 7 6 8 1 2 4) 2 = [(S6.mk 0 5 3 0 1 4, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 0 5 3 0 1 4, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_373 : contrib hExp (S6.mk 8 0 7 2 4 7) 2 = [] := by rfl
lemma contrib_hExp_2_374 : contrib hExp (S6.mk 8 0 7 2 10 1) 2 = [] := by rfl
lemma contrib_hExp_2_375 : contrib hExp (S6.mk 8 0 7 8 4 1) 2 = [] := by rfl
lemma contrib_hExp_2_376 : contrib hExp (S6.mk 8 1 6 6 1 6) 2 = [(S6.mk 1 0 1 5 0 6, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 1 0 1 5 0 6, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_377 : contrib hExp (S6.mk 8 1 6 6 7 0) 2 = [(S6.mk 1 0 1 5 6 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 1 0 1 5 6 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_378 : contrib hExp (S6.mk 8 1 6 12 1 0) 2 = [(S6.mk 1 0 1 11 0 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 1 0 1 11 0 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_379 : contrib hExp (S6.mk 8 1 8 6 3 2) 2 = [(S6.mk 1 0 3 5 2 2, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 1 0 3 5 2 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_380 : contrib hExp (S6.mk 8 1 12 6 1 0) 2 = [(S6.mk 1 0 7 5 0 0, 7, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 1 0 7 5 0 0, 7, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_381 : contrib hExp (S6.mk 8 3 6 2 3 6) 2 = [(S6.mk 1 2 1 1 2 6, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 1 2 1 1 2 6, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 1 0 1 6, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_382 : contrib hExp (S6.mk 8 3 6 2 9 0) 2 = [(S6.mk 1 2 1 1 8 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 1 2 1 1 8 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 1 0 7 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_383 : contrib hExp (S6.mk 8 3 6 8 3 0) 2 = [(S6.mk 1 2 1 7 2 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 1 2 1 7 2 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 1 6 1 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_384 : contrib hExp (S6.mk 8 5 6 4 5 0) 2 = [(S6.mk 1 4 1 3 4 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 1 4 1 3 4 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 3 1 2 3 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_385 : contrib hExp (S6.mk 8 5 8 4 1 2) 2 = [(S6.mk 1 4 3 3 0 2, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 1 4 3 3 0 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_386 : contrib hExp (S6.mk 10 0 7 4 4 3) 2 = [(S6.mk 0 0 2 4 4 3, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_387 : contrib hExp (S6.mk 10 0 9 4 0 5) 2 = [(S6.mk 0 0 4 4 0 5, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 0 1 3 0 4, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 5 0 1 3 0 4, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_388 : contrib hExp (S6.mk 10 0 11 4 2 1) 2 = [(S6.mk 0 0 6 4 2 1, 6, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 0 3 3 2 0, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 5 0 3 3 2 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_389 : contrib hExp (S6.mk 10 1 6 2 1 8) 2 = [(S6.mk 0 1 1 2 1 8, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 1 1 0 8, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 1 1 0 8, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_390 : contrib hExp (S6.mk 10 1 6 2 7 2) 2 = [(S6.mk 0 1 1 2 7 2, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 1 1 6 2, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 1 1 6 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_391 : contrib hExp (S6.mk 10 1 6 8 1 2) 2 = [(S6.mk 0 1 1 8 1 2, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 1 7 0 2, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 1 7 0 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_392 : contrib hExp (S6.mk 10 1 8 2 3 4) 2 = [(S6.mk 0 1 3 2 3 4, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 3 1 2 4, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 3 1 2 4, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_393 : contrib hExp (S6.mk 10 1 10 2 5 0) 2 = [(S6.mk 0 1 5 2 5 0, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 5 1 4 0, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 5 1 4 0, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_394 : contrib hExp (S6.mk 10 1 12 2 1 2) 2 = [(S6.mk 0 1 7 2 1 2, 7, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 7 1 0 2, 7, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 5 1 4 1 1 1, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 7 1 0 2, 7, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 8 0 4 0 0 1, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 5 1 4 1 1 1, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 8 0 4 0 0 1, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 10 1 1 0 1 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_395 : contrib hExp (S6.mk 10 2 7 0 0 9) 2 = [(S6.mk 0 2 2 0 0 9, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_396 : contrib hExp (S6.mk 10 2 7 0 6 3) 2 = [(S6.mk 0 2 2 0 6 3, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_397 : contrib hExp (S6.mk 10 2 7 6 0 3) 2 = [(S6.mk 0 2 2 6 0 3, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_398 : contrib hExp (S6.mk 10 2 9 0 2 5) 2 = [(S6.mk 0 2 4 0 2 5, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_399 : contrib hExp (S6.mk 10 2 11 0 4 1) 2 = [(S6.mk 0 2 6 0 4 1, 6, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_400 : contrib hExp (S6.mk 10 3 6 4 3 2) 2 = [(S6.mk 0 3 1 4 3 2, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 2 1 3 2 2, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 3 2 1 3 2 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 6 1 1 2 1 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_401 : contrib hExp (S6.mk 10 3 10 4 1 0) 2 = [(S6.mk 0 3 5 4 1 0, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 2 5 3 0 0, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 3 2 5 3 0 0, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_402 : contrib hExp (S6.mk 10 4 7 2 2 3) 2 = [(S6.mk 0 4 2 2 2 3, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 3 2 1 1 3, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 3 3 2 1 1 3, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 6 2 2 0 0 3, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_403 : contrib hExp (S6.mk 10 4 11 2 0 1) 2 = [(S6.mk 0 4 6 2 0 1, 6, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 4 3 1 0 0, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 5 4 3 1 0 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_404 : contrib hExp (S6.mk 10 5 6 0 5 2) 2 = [(S6.mk 0 5 1 0 5 2, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_405 : contrib hExp (S6.mk 10 5 8 0 1 4) 2 = [(S6.mk 0 5 3 0 1 4, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_406 : contrib hExp (S6.mk 10 5 10 0 3 0) 2 = [(S6.mk 0 5 5 0 3 0, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_407 : contrib hExp (S6.mk 10 7 6 2 1 2) 2 = [(S6.mk 0 7 1 2 1 2, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 6 1 1 0 2, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 3 6 1 1 0 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_408 : contrib hExp (S6.mk 10 8 7 0 0 3) 2 = [(S6.mk 0 8 2 0 0 3, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_409 : contrib hExp (S6.mk 11 0 6 5 0 6) 2 = [(S6.mk 1 0 1 5 0 6, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_410 : contrib hExp (S6.mk 11 0 6 5 6 0) 2 = [(S6.mk 1 0 1 5 6 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_411 : contrib hExp (S6.mk 11 0 6 11 0 0) 2 = [(S6.mk 1 0 1 11 0 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_412 : contrib hExp (S6.mk 11 1 7 3 5 1) 2 = [(S6.mk 1 1 2 3 5 1, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 0 2 2 4 1, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 0 2 2 4 1, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_413 : contrib hExp (S6.mk 11 1 9 3 1 3) 2 = [(S6.mk 1 1 4 3 1 3, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 0 4 2 0 3, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 6 1 1 2 1 2, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 4 0 4 2 0 3, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 9 0 1 1 0 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 6 1 1 2 1 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 9 0 1 1 0 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_414 : contrib hExp (S6.mk 11 2 6 1 2 6) 2 = [(S6.mk 1 2 1 1 2 6, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 1 0 1 6, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 1 0 1 6, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_415 : contrib hExp (S6.mk 11 2 6 1 8 0) 2 = [(S6.mk 1 2 1 1 8 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 1 0 7 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 1 0 7 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_416 : contrib hExp (S6.mk 11 2 6 7 2 0) 2 = [(S6.mk 1 2 1 7 2 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 1 6 1 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 1 6 1 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 7 0 1 5 0 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_417 : contrib hExp (S6.mk 11 2 8 1 4 2) 2 = [(S6.mk 1 2 3 1 4 2, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 3 0 3 2, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 3 0 3 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_418 : contrib hExp (S6.mk 11 2 10 1 0 4) 2 = [(S6.mk 1 2 5 1 0 4, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 6 2 2 0 0 3, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 6 2 2 0 0 3, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_419 : contrib hExp (S6.mk 11 2 12 1 2 0) 2 = [(S6.mk 1 2 7 1 2 0, 7, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 7 0 1 0, 7, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 7 0 1 0, 7, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_420 : contrib hExp (S6.mk 11 3 7 5 1 1) 2 = [(S6.mk 1 3 2 5 1 1, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 2 2 4 0 1, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 2 2 4 0 1, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_421 : contrib hExp (S6.mk 11 4 8 3 0 2) 2 = [(S6.mk 1 4 3 3 0 2, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_422 : contrib hExp (S6.mk 11 5 7 1 3 1) 2 = [(S6.mk 1 5 2 1 3 1, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 4 2 0 2 1, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 4 2 0 2 1, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_423 : contrib hExp (S6.mk 11 6 6 5 0 0) 2 = [(S6.mk 1 6 1 5 0 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_424 : contrib hExp (S6.mk 11 8 6 1 2 0) 2 = [(S6.mk 1 8 1 1 2 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 7 1 0 1 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 7 1 0 1 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_425 : contrib hExp (S6.mk 12 0 1 0 4 11) 2 = [] := by rfl
lemma contrib_hExp_2_426 : contrib hExp (S6.mk 12 0 1 0 10 5) 2 = [] := by rfl
lemma contrib_hExp_2_427 : contrib hExp (S6.mk 12 0 1 6 4 5) 2 = [] := by rfl
lemma contrib_hExp_2_428 : contrib hExp (S6.mk 12 0 3 0 0 13) 2 = [] := by rfl
lemma contrib_hExp_2_429 : contrib hExp (S6.mk 12 0 3 0 6 7) 2 = [] := by rfl
lemma contrib_hExp_2_430 : contrib hExp (S6.mk 12 0 3 0 12 1) 2 = [] := by rfl
lemma contrib_hExp_2_431 : contrib hExp (S6.mk 12 0 3 6 0 7) 2 = [] := by rfl
lemma contrib_hExp_2_432 : contrib hExp (S6.mk 12 0 3 6 6 1) 2 = [] := by rfl
lemma contrib_hExp_2_433 : contrib hExp (S6.mk 12 0 3 12 0 1) 2 = [] := by rfl
lemma contrib_hExp_2_434 : contrib hExp (S6.mk 12 0 5 0 2 9) 2 = [] := by rfl
lemma contrib_hExp_2_435 : contrib hExp (S6.mk 12 0 5 0 8 3) 2 = [] := by rfl
lemma contrib_hExp_2_436 : contrib hExp (S6.mk 12 0 5 6 2 3) 2 = [] := by rfl
lemma contrib_hExp_2_437 : contrib hExp (S6.mk 12 0 7 0 4 5) 2 = [(S6.mk 2 0 2 0 4 5, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_438 : contrib hExp (S6.mk 12 0 9 0 0 7) 2 = [(S6.mk 2 0 4 0 0 7, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_439 : contrib hExp (S6.mk 12 0 9 0 6 1) 2 = [(S6.mk 2 0 4 0 6 1, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_440 : contrib hExp (S6.mk 12 0 9 6 0 1) 2 = [(S6.mk 2 0 4 6 0 1, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 7 0 1 5 0 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 7 0 1 5 0 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_441 : contrib hExp (S6.mk 12 0 11 0 2 3) 2 = [(S6.mk 2 0 6 0 2 3, 6, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_442 : contrib hExp (S6.mk 12 0 15 0 0 1) 2 = [(S6.mk 2 0 10 0 0 1, 10, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_443 : contrib hExp (S6.mk 12 1 0 4 1 10) 2 = [] := by rfl
lemma contrib_hExp_2_444 : contrib hExp (S6.mk 12 1 0 4 7 4) 2 = [] := by rfl
lemma contrib_hExp_2_445 : contrib hExp (S6.mk 12 1 2 4 3 6) 2 = [] := by rfl
lemma contrib_hExp_2_446 : contrib hExp (S6.mk 12 1 2 4 9 0) 2 = [] := by rfl
lemma contrib_hExp_2_447 : contrib hExp (S6.mk 12 1 2 10 3 0) 2 = [] := by rfl
lemma contrib_hExp_2_448 : contrib hExp (S6.mk 12 1 4 4 5 2) 2 = [] := by rfl
lemma contrib_hExp_2_449 : contrib hExp (S6.mk 12 1 6 4 1 4) 2 = [(S6.mk 2 1 1 4 1 4, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 0 1 3 0 4, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 5 0 1 3 0 4, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_450 : contrib hExp (S6.mk 12 1 8 4 3 0) 2 = [(S6.mk 2 1 3 4 3 0, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 0 3 3 2 0, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 5 0 3 3 2 0, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_451 : contrib hExp (S6.mk 12 2 1 2 0 11) 2 = [] := by rfl
lemma contrib_hExp_2_452 : contrib hExp (S6.mk 12 2 3 2 2 7) 2 = [] := by rfl
lemma contrib_hExp_2_453 : contrib hExp (S6.mk 12 2 3 2 8 1) 2 = [] := by rfl
lemma contrib_hExp_2_454 : contrib hExp (S6.mk 12 2 3 8 2 1) 2 = [] := by rfl
lemma contrib_hExp_2_455 : contrib hExp (S6.mk 12 2 5 2 4 3) 2 = [] := by rfl
lemma contrib_hExp_2_456 : contrib hExp (S6.mk 12 2 9 2 2 1) 2 = [(S6.mk 2 2 4 2 2 1, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 1 4 1 1 1, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 7 2 1 1 2 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 5 1 4 1 1 1, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 8 0 4 0 0 1, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 10 1 1 0 1 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 7 2 1 1 2 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 10 1 1 0 1 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_457 : contrib hExp (S6.mk 12 3 0 0 3 10) 2 = [] := by rfl
lemma contrib_hExp_2_458 : contrib hExp (S6.mk 12 3 0 0 9 4) 2 = [] := by rfl
lemma contrib_hExp_2_459 : contrib hExp (S6.mk 12 3 0 6 3 4) 2 = [] := by rfl
lemma contrib_hExp_2_460 : contrib hExp (S6.mk 12 3 2 0 5 6) 2 = [] := by rfl
lemma contrib_hExp_2_461 : contrib hExp (S6.mk 12 3 2 0 11 0) 2 = [] := by rfl
lemma contrib_hExp_2_462 : contrib hExp (S6.mk 12 3 2 6 5 0) 2 = [] := by rfl
lemma contrib_hExp_2_463 : contrib hExp (S6.mk 12 3 4 0 1 8) 2 = [] := by rfl
lemma contrib_hExp_2_464 : contrib hExp (S6.mk 12 3 4 0 7 2) 2 = [] := by rfl
lemma contrib_hExp_2_465 : contrib hExp (S6.mk 12 3 4 6 1 2) 2 = [] := by rfl
lemma contrib_hExp_2_466 : contrib hExp (S6.mk 12 3 6 0 3 4) 2 = [(S6.mk 2 3 1 0 3 4, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_467 : contrib hExp (S6.mk 12 3 8 0 5 0) 2 = [(S6.mk 2 3 3 0 5 0, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_468 : contrib hExp (S6.mk 12 3 10 0 1 2) 2 = [(S6.mk 2 3 5 0 1 2, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_469 : contrib hExp (S6.mk 12 4 1 4 2 5) 2 = [] := by rfl
lemma contrib_hExp_2_470 : contrib hExp (S6.mk 12 4 3 4 4 1) 2 = [] := by rfl
lemma contrib_hExp_2_471 : contrib hExp (S6.mk 12 4 5 4 0 3) 2 = [] := by rfl
lemma contrib_hExp_2_472 : contrib hExp (S6.mk 12 5 0 2 5 4) 2 = [] := by rfl
lemma contrib_hExp_2_473 : contrib hExp (S6.mk 12 5 2 2 1 6) 2 = [] := by rfl
lemma contrib_hExp_2_474 : contrib hExp (S6.mk 12 5 2 2 7 0) 2 = [] := by rfl
lemma contrib_hExp_2_475 : contrib hExp (S6.mk 12 5 2 8 1 0) 2 = [] := by rfl
lemma contrib_hExp_2_476 : contrib hExp (S6.mk 12 5 4 2 3 2) 2 = [] := by rfl
lemma contrib_hExp_2_477 : contrib hExp (S6.mk 12 5 8 2 1 0) 2 = [(S6.mk 2 5 3 2 1 0, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 4 3 1 0 0, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 5 4 3 1 0 0, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_478 : contrib hExp (S6.mk 12 6 1 0 4 5) 2 = [] := by rfl
lemma contrib_hExp_2_479 : contrib hExp (S6.mk 12 6 3 0 0 7) 2 = [] := by rfl
lemma contrib_hExp_2_480 : contrib hExp (S6.mk 12 6 3 0 6 1) 2 = [] := by rfl
lemma contrib_hExp_2_481 : contrib hExp (S6.mk 12 6 3 6 0 1) 2 = [] := by rfl
lemma contrib_hExp_2_482 : contrib hExp (S6.mk 12 6 5 0 2 3) 2 = [] := by rfl
lemma contrib_hExp_2_483 : contrib hExp (S6.mk 12 6 9 0 0 1) 2 = [(S6.mk 2 6 4 0 0 1, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_484 : contrib hExp (S6.mk 12 7 0 4 1 4) 2 = [] := by rfl
lemma contrib_hExp_2_485 : contrib hExp (S6.mk 12 7 2 4 3 0) 2 = [] := by rfl
lemma contrib_hExp_2_486 : contrib hExp (S6.mk 12 8 1 2 0 5) 2 = [] := by rfl
lemma contrib_hExp_2_487 : contrib hExp (S6.mk 12 8 3 2 2 1) 2 = [] := by rfl
lemma contrib_hExp_2_488 : contrib hExp (S6.mk 12 9 0 0 3 4) 2 = [] := by rfl
lemma contrib_hExp_2_489 : contrib hExp (S6.mk 12 9 2 0 5 0) 2 = [] := by rfl
lemma contrib_hExp_2_490 : contrib hExp (S6.mk 12 9 4 0 1 2) 2 = [] := by rfl
lemma contrib_hExp_2_491 : contrib hExp (S6.mk 12 11 2 2 1 0) 2 = [] := by rfl
lemma contrib_hExp_2_492 : contrib hExp (S6.mk 12 12 3 0 0 1) 2 = [] := by rfl
lemma contrib_hExp_2_493 : contrib hExp (S6.mk 13 0 0 1 6 8) 2 = [] := by rfl
lemma contrib_hExp_2_494 : contrib hExp (S6.mk 13 0 0 1 12 2) 2 = [] := by rfl
lemma contrib_hExp_2_495 : contrib hExp (S6.mk 13 0 0 7 0 8) 2 = [] := by rfl
lemma contrib_hExp_2_496 : contrib hExp (S6.mk 13 0 0 7 6 2) 2 = [] := by rfl
lemma contrib_hExp_2_497 : contrib hExp (S6.mk 13 0 2 1 2 10) 2 = [] := by rfl
lemma contrib_hExp_2_498 : contrib hExp (S6.mk 13 0 2 1 8 4) 2 = [] := by rfl
lemma contrib_hExp_2_499 : contrib hExp (S6.mk 13 0 2 7 2 4) 2 = [] := by rfl
lemma contrib_hExp_2_500 : contrib hExp (S6.mk 13 0 4 1 4 6) 2 = [] := by rfl
lemma contrib_hExp_2_501 : contrib hExp (S6.mk 13 0 4 1 10 0) 2 = [] := by rfl
lemma contrib_hExp_2_502 : contrib hExp (S6.mk 13 0 4 7 4 0) 2 = [] := by rfl
lemma contrib_hExp_2_503 : contrib hExp (S6.mk 13 0 6 1 0 8) 2 = [(S6.mk 3 0 1 1 0 8, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_504 : contrib hExp (S6.mk 13 0 6 1 6 2) 2 = [(S6.mk 3 0 1 1 6 2, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_505 : contrib hExp (S6.mk 13 0 6 7 0 2) 2 = [(S6.mk 3 0 1 7 0 2, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_506 : contrib hExp (S6.mk 13 0 8 1 2 4) 2 = [(S6.mk 3 0 3 1 2 4, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_507 : contrib hExp (S6.mk 13 0 10 1 4 0) 2 = [(S6.mk 3 0 5 1 4 0, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_508 : contrib hExp (S6.mk 13 0 12 1 0 2) 2 = [(S6.mk 3 0 7 1 0 2, 7, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 8 0 4 0 0 1, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 8 0 4 0 0 1, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_509 : contrib hExp (S6.mk 13 1 1 5 5 3) 2 = [] := by rfl
lemma contrib_hExp_2_510 : contrib hExp (S6.mk 13 1 3 5 1 5) 2 = [] := by rfl
lemma contrib_hExp_2_511 : contrib hExp (S6.mk 13 1 5 5 3 1) 2 = [] := by rfl
lemma contrib_hExp_2_512 : contrib hExp (S6.mk 13 2 0 3 2 8) 2 = [] := by rfl
lemma contrib_hExp_2_513 : contrib hExp (S6.mk 13 2 0 3 8 2) 2 = [] := by rfl
lemma contrib_hExp_2_514 : contrib hExp (S6.mk 13 2 0 9 2 2) 2 = [] := by rfl
lemma contrib_hExp_2_515 : contrib hExp (S6.mk 13 2 2 3 4 4) 2 = [] := by rfl
lemma contrib_hExp_2_516 : contrib hExp (S6.mk 13 2 4 3 0 6) 2 = [] := by rfl
lemma contrib_hExp_2_517 : contrib hExp (S6.mk 13 2 4 3 6 0) 2 = [] := by rfl
lemma contrib_hExp_2_518 : contrib hExp (S6.mk 13 2 4 9 0 0) 2 = [] := by rfl
lemma contrib_hExp_2_519 : contrib hExp (S6.mk 13 2 6 3 2 2) 2 = [(S6.mk 3 2 1 3 2 2, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 6 1 1 2 1 2, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 6 1 1 2 1 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 9 0 1 1 0 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_520 : contrib hExp (S6.mk 13 2 10 3 0 0) 2 = [(S6.mk 3 2 5 3 0 0, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_521 : contrib hExp (S6.mk 13 3 1 1 1 9) 2 = [] := by rfl
lemma contrib_hExp_2_522 : contrib hExp (S6.mk 13 3 1 1 7 3) 2 = [] := by rfl
lemma contrib_hExp_2_523 : contrib hExp (S6.mk 13 3 1 7 1 3) 2 = [] := by rfl
lemma contrib_hExp_2_524 : contrib hExp (S6.mk 13 3 3 1 3 5) 2 = [] := by rfl
lemma contrib_hExp_2_525 : contrib hExp (S6.mk 13 3 5 1 5 1) 2 = [] := by rfl
lemma contrib_hExp_2_526 : contrib hExp (S6.mk 13 3 7 1 1 3) 2 = [(S6.mk 3 3 2 1 1 3, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 6 2 2 0 0 3, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 6 2 2 0 0 3, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_527 : contrib hExp (S6.mk 13 4 0 5 4 2) 2 = [] := by rfl
lemma contrib_hExp_2_528 : contrib hExp (S6.mk 13 4 2 5 0 4) 2 = [] := by rfl
lemma contrib_hExp_2_529 : contrib hExp (S6.mk 13 4 4 5 2 0) 2 = [] := by rfl
lemma contrib_hExp_2_530 : contrib hExp (S6.mk 13 5 1 3 3 3) 2 = [] := by rfl
lemma contrib_hExp_2_531 : contrib hExp (S6.mk 13 5 5 3 1 1) 2 = [] := by rfl
lemma contrib_hExp_2_532 : contrib hExp (S6.mk 13 6 0 1 0 8) 2 = [] := by rfl
lemma contrib_hExp_2_533 : contrib hExp (S6.mk 13 6 0 1 6 2) 2 = [] := by rfl
lemma contrib_hExp_2_534 : contrib hExp (S6.mk 13 6 0 7 0 2) 2 = [] := by rfl
lemma contrib_hExp_2_535 : contrib hExp (S6.mk 13 6 2 1 2 4) 2 = [] := by rfl
lemma contrib_hExp_2_536 : contrib hExp (S6.mk 13 6 4 1 4 0) 2 = [] := by rfl
lemma contrib_hExp_2_537 : contrib hExp (S6.mk 13 6 6 1 0 2) 2 = [(S6.mk 3 6 1 1 0 2, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_538 : contrib hExp (S6.mk 13 8 0 3 2 2) 2 = [] := by rfl
lemma contrib_hExp_2_539 : contrib hExp (S6.mk 13 8 4 3 0 0) 2 = [] := by rfl
lemma contrib_hExp_2_540 : contrib hExp (S6.mk 13 9 1 1 1 3) 2 = [] := by rfl
lemma contrib_hExp_2_541 : contrib hExp (S6.mk 13 12 0 1 0 2) 2 = [] := by rfl
lemma contrib_hExp_2_542 : contrib hExp (S6.mk 14 0 1 2 4 7) 2 = [] := by rfl
lemma contrib_hExp_2_543 : contrib hExp (S6.mk 14 0 1 2 10 1) 2 = [] := by rfl
lemma contrib_hExp_2_544 : contrib hExp (S6.mk 14 0 1 8 4 1) 2 = [] := by rfl
lemma contrib_hExp_2_545 : contrib hExp (S6.mk 14 0 3 2 0 9) 2 = [] := by rfl
lemma contrib_hExp_2_546 : contrib hExp (S6.mk 14 0 3 2 6 3) 2 = [] := by rfl
lemma contrib_hExp_2_547 : contrib hExp (S6.mk 14 0 3 8 0 3) 2 = [] := by rfl
lemma contrib_hExp_2_548 : contrib hExp (S6.mk 14 0 5 2 2 5) 2 = [] := by rfl
lemma contrib_hExp_2_549 : contrib hExp (S6.mk 14 0 7 2 4 1) 2 = [(S6.mk 4 0 2 2 4 1, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_550 : contrib hExp (S6.mk 14 0 9 2 0 3) 2 = [(S6.mk 4 0 4 2 0 3, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 9 0 1 1 0 2, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 9 0 1 1 0 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_551 : contrib hExp (S6.mk 14 1 0 0 1 12) 2 = [] := by rfl
lemma contrib_hExp_2_552 : contrib hExp (S6.mk 14 1 0 0 7 6) 2 = [] := by rfl
lemma contrib_hExp_2_553 : contrib hExp (S6.mk 14 1 0 0 13 0) 2 = [] := by rfl
lemma contrib_hExp_2_554 : contrib hExp (S6.mk 14 1 0 6 1 6) 2 = [] := by rfl
lemma contrib_hExp_2_555 : contrib hExp (S6.mk 14 1 0 6 7 0) 2 = [] := by rfl
lemma contrib_hExp_2_556 : contrib hExp (S6.mk 14 1 0 12 1 0) 2 = [] := by rfl
lemma contrib_hExp_2_557 : contrib hExp (S6.mk 14 1 2 0 3 8) 2 = [] := by rfl
lemma contrib_hExp_2_558 : contrib hExp (S6.mk 14 1 2 0 9 2) 2 = [] := by rfl
lemma contrib_hExp_2_559 : contrib hExp (S6.mk 14 1 2 6 3 2) 2 = [] := by rfl
lemma contrib_hExp_2_560 : contrib hExp (S6.mk 14 1 4 0 5 4) 2 = [] := by rfl
lemma contrib_hExp_2_561 : contrib hExp (S6.mk 14 1 6 0 1 6) 2 = [(S6.mk 4 1 1 0 1 6, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_562 : contrib hExp (S6.mk 14 1 6 0 7 0) 2 = [(S6.mk 4 1 1 0 7 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_563 : contrib hExp (S6.mk 14 1 6 6 1 0) 2 = [(S6.mk 4 1 1 6 1 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 7 0 1 5 0 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 7 0 1 5 0 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_564 : contrib hExp (S6.mk 14 1 8 0 3 2) 2 = [(S6.mk 4 1 3 0 3 2, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_565 : contrib hExp (S6.mk 14 1 12 0 1 0) 2 = [(S6.mk 4 1 7 0 1 0, 7, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_566 : contrib hExp (S6.mk 14 2 1 4 0 7) 2 = [] := by rfl
lemma contrib_hExp_2_567 : contrib hExp (S6.mk 14 2 1 4 6 1) 2 = [] := by rfl
lemma contrib_hExp_2_568 : contrib hExp (S6.mk 14 2 1 10 0 1) 2 = [] := by rfl
lemma contrib_hExp_2_569 : contrib hExp (S6.mk 14 2 3 4 2 3) 2 = [] := by rfl
lemma contrib_hExp_2_570 : contrib hExp (S6.mk 14 2 7 4 0 1) 2 = [(S6.mk 4 2 2 4 0 1, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_571 : contrib hExp (S6.mk 14 3 0 2 3 6) 2 = [] := by rfl
lemma contrib_hExp_2_572 : contrib hExp (S6.mk 14 3 0 2 9 0) 2 = [] := by rfl
lemma contrib_hExp_2_573 : contrib hExp (S6.mk 14 3 0 8 3 0) 2 = [] := by rfl
lemma contrib_hExp_2_574 : contrib hExp (S6.mk 14 3 2 2 5 2) 2 = [] := by rfl
lemma contrib_hExp_2_575 : contrib hExp (S6.mk 14 3 4 2 1 4) 2 = [] := by rfl
lemma contrib_hExp_2_576 : contrib hExp (S6.mk 14 3 6 2 3 0) 2 = [(S6.mk 4 3 1 2 3 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 7 2 1 1 2 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 7 2 1 1 2 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 10 1 1 0 1 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_577 : contrib hExp (S6.mk 14 4 1 0 2 7) 2 = [] := by rfl
lemma contrib_hExp_2_578 : contrib hExp (S6.mk 14 4 1 0 8 1) 2 = [] := by rfl
lemma contrib_hExp_2_579 : contrib hExp (S6.mk 14 4 1 6 2 1) 2 = [] := by rfl
lemma contrib_hExp_2_580 : contrib hExp (S6.mk 14 4 3 0 4 3) 2 = [] := by rfl
lemma contrib_hExp_2_581 : contrib hExp (S6.mk 14 4 5 0 0 5) 2 = [] := by rfl
lemma contrib_hExp_2_582 : contrib hExp (S6.mk 14 4 7 0 2 1) 2 = [(S6.mk 4 4 2 0 2 1, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_583 : contrib hExp (S6.mk 14 5 0 4 5 0) 2 = [] := by rfl
lemma contrib_hExp_2_584 : contrib hExp (S6.mk 14 5 2 4 1 2) 2 = [] := by rfl
lemma contrib_hExp_2_585 : contrib hExp (S6.mk 14 6 1 2 4 1) 2 = [] := by rfl
lemma contrib_hExp_2_586 : contrib hExp (S6.mk 14 6 3 2 0 3) 2 = [] := by rfl
lemma contrib_hExp_2_587 : contrib hExp (S6.mk 14 7 0 0 1 6) 2 = [] := by rfl
lemma contrib_hExp_2_588 : contrib hExp (S6.mk 14 7 0 0 7 0) 2 = [] := by rfl
lemma contrib_hExp_2_589 : contrib hExp (S6.mk 14 7 0 6 1 0) 2 = [] := by rfl
lemma contrib_hExp_2_590 : contrib hExp (S6.mk 14 7 2 0 3 2) 2 = [] := by rfl
lemma contrib_hExp_2_591 : contrib hExp (S6.mk 14 7 6 0 1 0) 2 = [(S6.mk 4 7 1 0 1 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_592 : contrib hExp (S6.mk 14 8 1 4 0 1) 2 = [] := by rfl
lemma contrib_hExp_2_593 : contrib hExp (S6.mk 14 9 0 2 3 0) 2 = [] := by rfl
lemma contrib_hExp_2_594 : contrib hExp (S6.mk 14 10 1 0 2 1) 2 = [] := by rfl
lemma contrib_hExp_2_595 : contrib hExp (S6.mk 14 13 0 0 1 0) 2 = [] := by rfl
lemma contrib_hExp_2_596 : contrib hExp (S6.mk 15 0 0 3 0 10) 2 = [] := by rfl
lemma contrib_hExp_2_597 : contrib hExp (S6.mk 15 0 0 3 6 4) 2 = [] := by rfl
lemma contrib_hExp_2_598 : contrib hExp (S6.mk 15 0 2 3 2 6) 2 = [] := by rfl
lemma contrib_hExp_2_599 : contrib hExp (S6.mk 15 0 2 3 8 0) 2 = [] := by rfl
lemma contrib_hExp_2_600 : contrib hExp (S6.mk 15 0 2 9 2 0) 2 = [] := by rfl
lemma contrib_hExp_2_601 : contrib hExp (S6.mk 15 0 4 3 4 2) 2 = [] := by rfl
lemma contrib_hExp_2_602 : contrib hExp (S6.mk 15 0 6 3 0 4) 2 = [(S6.mk 5 0 1 3 0 4, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_603 : contrib hExp (S6.mk 15 0 8 3 2 0) 2 = [(S6.mk 5 0 3 3 2 0, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_604 : contrib hExp (S6.mk 15 1 1 1 5 5) 2 = [] := by rfl
lemma contrib_hExp_2_605 : contrib hExp (S6.mk 15 1 3 1 1 7) 2 = [] := by rfl
lemma contrib_hExp_2_606 : contrib hExp (S6.mk 15 1 3 1 7 1) 2 = [] := by rfl
lemma contrib_hExp_2_607 : contrib hExp (S6.mk 15 1 3 7 1 1) 2 = [] := by rfl
lemma contrib_hExp_2_608 : contrib hExp (S6.mk 15 1 5 1 3 3) 2 = [] := by rfl
lemma contrib_hExp_2_609 : contrib hExp (S6.mk 15 1 9 1 1 1) 2 = [(S6.mk 5 1 4 1 1 1, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 8 0 4 0 0 1, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 10 1 1 0 1 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 8 0 4 0 0 1, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 10 1 1 0 1 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_610 : contrib hExp (S6.mk 15 2 0 5 2 4) 2 = [] := by rfl
lemma contrib_hExp_2_611 : contrib hExp (S6.mk 15 2 2 5 4 0) 2 = [] := by rfl
lemma contrib_hExp_2_612 : contrib hExp (S6.mk 15 2 4 5 0 2) 2 = [] := by rfl
lemma contrib_hExp_2_613 : contrib hExp (S6.mk 15 3 1 3 1 5) 2 = [] := by rfl
lemma contrib_hExp_2_614 : contrib hExp (S6.mk 15 3 3 3 3 1) 2 = [] := by rfl
lemma contrib_hExp_2_615 : contrib hExp (S6.mk 15 4 0 1 4 4) 2 = [] := by rfl
lemma contrib_hExp_2_616 : contrib hExp (S6.mk 15 4 2 1 0 6) 2 = [] := by rfl
lemma contrib_hExp_2_617 : contrib hExp (S6.mk 15 4 2 1 6 0) 2 = [] := by rfl
lemma contrib_hExp_2_618 : contrib hExp (S6.mk 15 4 2 7 0 0) 2 = [] := by rfl
lemma contrib_hExp_2_619 : contrib hExp (S6.mk 15 4 4 1 2 2) 2 = [] := by rfl
lemma contrib_hExp_2_620 : contrib hExp (S6.mk 15 4 8 1 0 0) 2 = [(S6.mk 5 4 3 1 0 0, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_621 : contrib hExp (S6.mk 15 6 0 3 0 4) 2 = [] := by rfl
lemma contrib_hExp_2_622 : contrib hExp (S6.mk 15 6 2 3 2 0) 2 = [] := by rfl
lemma contrib_hExp_2_623 : contrib hExp (S6.mk 15 7 3 1 1 1) 2 = [] := by rfl
lemma contrib_hExp_2_624 : contrib hExp (S6.mk 15 10 2 1 0 0) 2 = [] := by rfl
lemma contrib_hExp_2_625 : contrib hExp (S6.mk 16 0 1 4 4 3) 2 = [] := by rfl
lemma contrib_hExp_2_626 : contrib hExp (S6.mk 16 0 3 4 0 5) 2 = [] := by rfl
lemma contrib_hExp_2_627 : contrib hExp (S6.mk 16 0 5 4 2 1) 2 = [] := by rfl
lemma contrib_hExp_2_628 : contrib hExp (S6.mk 16 1 0 2 1 8) 2 = [] := by rfl
lemma contrib_hExp_2_629 : contrib hExp (S6.mk 16 1 0 2 7 2) 2 = [] := by rfl
lemma contrib_hExp_2_630 : contrib hExp (S6.mk 16 1 0 8 1 2) 2 = [] := by rfl
lemma contrib_hExp_2_631 : contrib hExp (S6.mk 16 1 2 2 3 4) 2 = [] := by rfl
lemma contrib_hExp_2_632 : contrib hExp (S6.mk 16 1 4 2 5 0) 2 = [] := by rfl
lemma contrib_hExp_2_633 : contrib hExp (S6.mk 16 1 6 2 1 2) 2 = [(S6.mk 6 1 1 2 1 2, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 9 0 1 1 0 2, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 9 0 1 1 0 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_634 : contrib hExp (S6.mk 16 2 1 0 0 9) 2 = [] := by rfl
lemma contrib_hExp_2_635 : contrib hExp (S6.mk 16 2 1 0 6 3) 2 = [] := by rfl
lemma contrib_hExp_2_636 : contrib hExp (S6.mk 16 2 1 6 0 3) 2 = [] := by rfl
lemma contrib_hExp_2_637 : contrib hExp (S6.mk 16 2 3 0 2 5) 2 = [] := by rfl
lemma contrib_hExp_2_638 : contrib hExp (S6.mk 16 2 5 0 4 1) 2 = [] := by rfl
lemma contrib_hExp_2_639 : contrib hExp (S6.mk 16 2 7 0 0 3) 2 = [(S6.mk 6 2 2 0 0 3, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_640 : contrib hExp (S6.mk 16 3 0 4 3 2) 2 = [] := by rfl
lemma contrib_hExp_2_641 : contrib hExp (S6.mk 16 3 4 4 1 0) 2 = [] := by rfl
lemma contrib_hExp_2_642 : contrib hExp (S6.mk 16 4 1 2 2 3) 2 = [] := by rfl
lemma contrib_hExp_2_643 : contrib hExp (S6.mk 16 4 5 2 0 1) 2 = [] := by rfl
lemma contrib_hExp_2_644 : contrib hExp (S6.mk 16 5 0 0 5 2) 2 = [] := by rfl
lemma contrib_hExp_2_645 : contrib hExp (S6.mk 16 5 2 0 1 4) 2 = [] := by rfl
lemma contrib_hExp_2_646 : contrib hExp (S6.mk 16 5 4 0 3 0) 2 = [] := by rfl
lemma contrib_hExp_2_647 : contrib hExp (S6.mk 16 7 0 2 1 2) 2 = [] := by rfl
lemma contrib_hExp_2_648 : contrib hExp (S6.mk 16 8 1 0 0 3) 2 = [] := by rfl
lemma contrib_hExp_2_649 : contrib hExp (S6.mk 17 0 0 5 0 6) 2 = [] := by rfl
lemma contrib_hExp_2_650 : contrib hExp (S6.mk 17 0 0 5 6 0) 2 = [] := by rfl
lemma contrib_hExp_2_651 : contrib hExp (S6.mk 17 0 0 11 0 0) 2 = [] := by rfl
lemma contrib_hExp_2_652 : contrib hExp (S6.mk 17 0 2 5 2 2) 2 = [] := by rfl
lemma contrib_hExp_2_653 : contrib hExp (S6.mk 17 0 6 5 0 0) 2 = [(S6.mk 7 0 1 5 0 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_654 : contrib hExp (S6.mk 17 1 1 3 5 1) 2 = [] := by rfl
lemma contrib_hExp_2_655 : contrib hExp (S6.mk 17 1 3 3 1 3) 2 = [] := by rfl
lemma contrib_hExp_2_656 : contrib hExp (S6.mk 17 2 0 1 2 6) 2 = [] := by rfl
lemma contrib_hExp_2_657 : contrib hExp (S6.mk 17 2 0 1 8 0) 2 = [] := by rfl
lemma contrib_hExp_2_658 : contrib hExp (S6.mk 17 2 0 7 2 0) 2 = [] := by rfl
lemma contrib_hExp_2_659 : contrib hExp (S6.mk 17 2 2 1 4 2) 2 = [] := by rfl
lemma contrib_hExp_2_660 : contrib hExp (S6.mk 17 2 4 1 0 4) 2 = [] := by rfl
lemma contrib_hExp_2_661 : contrib hExp (S6.mk 17 2 6 1 2 0) 2 = [(S6.mk 7 2 1 1 2 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 10 1 1 0 1 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 10 1 1 0 1 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_662 : contrib hExp (S6.mk 17 3 1 5 1 1) 2 = [] := by rfl
lemma contrib_hExp_2_663 : contrib hExp (S6.mk 17 4 0 3 4 0) 2 = [] := by rfl
lemma contrib_hExp_2_664 : contrib hExp (S6.mk 17 4 2 3 0 2) 2 = [] := by rfl
lemma contrib_hExp_2_665 : contrib hExp (S6.mk 17 5 1 1 3 1) 2 = [] := by rfl
lemma contrib_hExp_2_666 : contrib hExp (S6.mk 17 6 0 5 0 0) 2 = [] := by rfl
lemma contrib_hExp_2_667 : contrib hExp (S6.mk 17 8 0 1 2 0) 2 = [] := by rfl
lemma contrib_hExp_2_668 : contrib hExp (S6.mk 18 0 1 0 4 5) 2 = [] := by rfl
lemma contrib_hExp_2_669 : contrib hExp (S6.mk 18 0 3 0 0 7) 2 = [] := by rfl
lemma contrib_hExp_2_670 : contrib hExp (S6.mk 18 0 3 0 6 1) 2 = [] := by rfl
lemma contrib_hExp_2_671 : contrib hExp (S6.mk 18 0 3 6 0 1) 2 = [] := by rfl
lemma contrib_hExp_2_672 : contrib hExp (S6.mk 18 0 5 0 2 3) 2 = [] := by rfl
lemma contrib_hExp_2_673 : contrib hExp (S6.mk 18 0 9 0 0 1) 2 = [(S6.mk 8 0 4 0 0 1, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_674 : contrib hExp (S6.mk 18 1 0 4 1 4) 2 = [] := by rfl
lemma contrib_hExp_2_675 : contrib hExp (S6.mk 18 1 2 4 3 0) 2 = [] := by rfl
lemma contrib_hExp_2_676 : contrib hExp (S6.mk 18 2 1 2 0 5) 2 = [] := by rfl
lemma contrib_hExp_2_677 : contrib hExp (S6.mk 18 2 3 2 2 1) 2 = [] := by rfl
lemma contrib_hExp_2_678 : contrib hExp (S6.mk 18 3 0 0 3 4) 2 = [] := by rfl
lemma contrib_hExp_2_679 : contrib hExp (S6.mk 18 3 2 0 5 0) 2 = [] := by rfl
lemma contrib_hExp_2_680 : contrib hExp (S6.mk 18 3 4 0 1 2) 2 = [] := by rfl
lemma contrib_hExp_2_681 : contrib hExp (S6.mk 18 5 2 2 1 0) 2 = [] := by rfl
lemma contrib_hExp_2_682 : contrib hExp (S6.mk 18 6 3 0 0 1) 2 = [] := by rfl
lemma contrib_hExp_2_683 : contrib hExp (S6.mk 19 0 0 1 0 8) 2 = [] := by rfl
lemma contrib_hExp_2_684 : contrib hExp (S6.mk 19 0 0 1 6 2) 2 = [] := by rfl
lemma contrib_hExp_2_685 : contrib hExp (S6.mk 19 0 0 7 0 2) 2 = [] := by rfl
lemma contrib_hExp_2_686 : contrib hExp (S6.mk 19 0 2 1 2 4) 2 = [] := by rfl
lemma contrib_hExp_2_687 : contrib hExp (S6.mk 19 0 4 1 4 0) 2 = [] := by rfl
lemma contrib_hExp_2_688 : contrib hExp (S6.mk 19 0 6 1 0 2) 2 = [(S6.mk 9 0 1 1 0 2, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_689 : contrib hExp (S6.mk 19 2 0 3 2 2) 2 = [] := by rfl
lemma contrib_hExp_2_690 : contrib hExp (S6.mk 19 2 4 3 0 0) 2 = [] := by rfl
lemma contrib_hExp_2_691 : contrib hExp (S6.mk 19 3 1 1 1 3) 2 = [] := by rfl
lemma contrib_hExp_2_692 : contrib hExp (S6.mk 19 6 0 1 0 2) 2 = [] := by rfl
lemma contrib_hExp_2_693 : contrib hExp (S6.mk 20 0 1 2 4 1) 2 = [] := by rfl
lemma contrib_hExp_2_694 : contrib hExp (S6.mk 20 0 3 2 0 3) 2 = [] := by rfl
lemma contrib_hExp_2_695 : contrib hExp (S6.mk 20 1 0 0 1 6) 2 = [] := by rfl
lemma contrib_hExp_2_696 : contrib hExp (S6.mk 20 1 0 0 7 0) 2 = [] := by rfl
lemma contrib_hExp_2_697 : contrib hExp (S6.mk 20 1 0 6 1 0) 2 = [] := by rfl
lemma contrib_hExp_2_698 : contrib hExp (S6.mk 20 1 2 0 3 2) 2 = [] := by rfl
lemma contrib_hExp_2_699 : contrib hExp (S6.mk 20 1 6 0 1 0) 2 = [(S6.mk 10 1 1 0 1 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_2_700 : contrib hExp (S6.mk 20 2 1 4 0 1) 2 = [] := by rfl
lemma contrib_hExp_2_701 : contrib hExp (S6.mk 20 3 0 2 3 0) 2 = [] := by rfl
lemma contrib_hExp_2_702 : contrib hExp (S6.mk 20 4 1 0 2 1) 2 = [] := by rfl
lemma contrib_hExp_2_703 : contrib hExp (S6.mk 20 7 0 0 1 0) 2 = [] := by rfl
lemma contrib_hExp_2_704 : contrib hExp (S6.mk 21 0 0 3 0 4) 2 = [] := by rfl
lemma contrib_hExp_2_705 : contrib hExp (S6.mk 21 0 2 3 2 0) 2 = [] := by rfl
lemma contrib_hExp_2_706 : contrib hExp (S6.mk 21 1 3 1 1 1) 2 = [] := by rfl
lemma contrib_hExp_2_707 : contrib hExp (S6.mk 21 4 2 1 0 0) 2 = [] := by rfl
lemma contrib_hExp_2_708 : contrib hExp (S6.mk 22 1 0 2 1 2) 2 = [] := by rfl
lemma contrib_hExp_2_709 : contrib hExp (S6.mk 22 2 1 0 0 3) 2 = [] := by rfl
lemma contrib_hExp_2_710 : contrib hExp (S6.mk 23 0 0 5 0 0) 2 = [] := by rfl
lemma contrib_hExp_2_711 : contrib hExp (S6.mk 23 2 0 1 2 0) 2 = [] := by rfl
lemma contrib_hExp_2_712 : contrib hExp (S6.mk 24 0 3 0 0 1) 2 = [] := by rfl
lemma contrib_hExp_2_713 : contrib hExp (S6.mk 25 0 0 1 0 2) 2 = [] := by rfl
lemma contrib_hExp_2_714 : contrib hExp (S6.mk 26 1 0 0 1 0) 2 = [] := by rfl

lemma contrib_h2Exp0_0_0 : contrib (h2Exp 0) (S6.mk 0 0 9 6 0 13) 0 = [] := by rfl
lemma contrib_h2Exp0_0_1 : contrib (h2Exp 0) (S6.mk 0 0 9 6 6 7) 0 = [] := by rfl
lemma contrib_h2Exp0_0_2 : contrib (h2Exp 0) (S6.mk 0 0 9 6 12 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_3 : contrib (h2Exp 0) (S6.mk 0 0 9 12 0 7) 0 = [] := by rfl
lemma contrib_h2Exp0_0_4 : contrib (h2Exp 0) (S6.mk 0 0 9 12 6 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_5 : contrib (h2Exp 0) (S6.mk 0 0 9 18 0 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_6 : contrib (h2Exp 0) (S6.mk 0 0 11 6 8 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_7 : contrib (h2Exp 0) (S6.mk 0 0 11 12 2 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_8 : contrib (h2Exp 0) (S6.mk 0 0 15 6 0 7) 0 = [] := by rfl
lemma contrib_h2Exp0_0_9 : contrib (h2Exp 0) (S6.mk 0 0 15 6 6 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_10 : contrib (h2Exp 0) (S6.mk 0 0 17 6 2 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_11 : contrib (h2Exp 0) (S6.mk 0 0 21 6 0 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_12 : contrib (h2Exp 0) (S6.mk 0 1 12 4 1 10) 0 = [] := by rfl
lemma contrib_h2Exp0_0_13 : contrib (h2Exp 0) (S6.mk 0 1 14 4 3 6) 0 = [] := by rfl
lemma contrib_h2Exp0_0_14 : contrib (h2Exp 0) (S6.mk 0 1 16 4 5 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_15 : contrib (h2Exp 0) (S6.mk 0 1 18 4 1 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_16 : contrib (h2Exp 0) (S6.mk 0 2 11 2 4 9) 0 = [(S6.mk 1 0 1 1 3 7, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_17 : contrib (h2Exp 0) (S6.mk 0 2 11 2 10 3) 0 = [(S6.mk 1 0 1 1 9 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_18 : contrib (h2Exp 0) (S6.mk 0 2 11 8 4 3) 0 = [(S6.mk 1 0 1 7 3 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_19 : contrib (h2Exp 0) (S6.mk 0 2 13 2 0 11) 0 = [] := by rfl
lemma contrib_h2Exp0_0_20 : contrib (h2Exp 0) (S6.mk 0 2 15 2 2 7) 0 = [(S6.mk 1 0 5 1 1 5, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_21 : contrib (h2Exp 0) (S6.mk 0 2 17 2 4 3) 0 = [(S6.mk 1 0 7 1 3 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_22 : contrib (h2Exp 0) (S6.mk 0 2 19 2 0 5) 0 = [] := by rfl
lemma contrib_h2Exp0_0_23 : contrib (h2Exp 0) (S6.mk 0 3 10 6 1 8) 0 = [(S6.mk 1 1 0 5 0 6, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_24 : contrib (h2Exp 0) (S6.mk 0 3 10 12 1 2) 0 = [(S6.mk 1 1 0 11 0 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_25 : contrib (h2Exp 0) (S6.mk 0 3 12 6 3 4) 0 = [(S6.mk 1 1 2 5 2 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_26 : contrib (h2Exp 0) (S6.mk 0 3 16 6 1 2) 0 = [(S6.mk 1 1 6 5 0 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_27 : contrib (h2Exp 0) (S6.mk 0 4 11 4 6 3) 0 = [(S6.mk 1 2 1 3 5 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_28 : contrib (h2Exp 0) (S6.mk 0 4 13 4 2 5) 0 = [(S6.mk 1 2 3 3 1 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_29 : contrib (h2Exp 0) (S6.mk 0 4 17 4 0 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_30 : contrib (h2Exp 0) (S6.mk 0 5 10 2 3 8) 0 = [(S6.mk 1 0 1 1 3 7, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 1 3 0 1 2 6, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_31 : contrib (h2Exp 0) (S6.mk 0 5 12 2 5 4) 0 = [(S6.mk 1 0 3 1 5 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 1 3 2 1 4 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_32 : contrib (h2Exp 0) (S6.mk 0 5 14 2 1 6) 0 = [(S6.mk 1 0 5 1 1 5, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 1 3 4 1 0 4, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_33 : contrib (h2Exp 0) (S6.mk 0 5 16 2 3 2) 0 = [(S6.mk 1 0 7 1 3 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 1 3 6 1 2 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_34 : contrib (h2Exp 0) (S6.mk 0 6 9 6 0 7) 0 = [(S6.mk 1 1 0 5 0 6, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_35 : contrib (h2Exp 0) (S6.mk 0 6 9 6 6 1) 0 = [(S6.mk 1 1 0 5 6 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_36 : contrib (h2Exp 0) (S6.mk 0 6 9 12 0 1) 0 = [(S6.mk 1 1 0 11 0 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_37 : contrib (h2Exp 0) (S6.mk 0 6 11 6 2 3) 0 = [(S6.mk 1 1 2 5 2 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 1 4 1 5 1 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_38 : contrib (h2Exp 0) (S6.mk 0 7 10 4 5 2) 0 = [(S6.mk 1 2 1 3 5 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 1 5 0 3 4 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_39 : contrib (h2Exp 0) (S6.mk 0 7 12 4 1 4) 0 = [(S6.mk 1 2 3 3 1 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 1 5 2 3 0 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_40 : contrib (h2Exp 0) (S6.mk 0 8 11 2 4 3) 0 = [(S6.mk 1 3 2 1 4 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 1 6 1 1 3 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_41 : contrib (h2Exp 0) (S6.mk 0 8 13 2 0 5) 0 = [(S6.mk 1 3 4 1 0 4, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_42 : contrib (h2Exp 0) (S6.mk 0 12 9 6 0 1) 0 = [(S6.mk 1 7 0 5 0 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_43 : contrib (h2Exp 0) (S6.mk 1 0 12 7 0 8) 0 = [] := by rfl
lemma contrib_h2Exp0_0_44 : contrib (h2Exp 0) (S6.mk 1 0 12 7 6 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_45 : contrib (h2Exp 0) (S6.mk 1 0 14 7 2 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_46 : contrib (h2Exp 0) (S6.mk 1 0 18 7 0 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_47 : contrib (h2Exp 0) (S6.mk 1 1 13 5 5 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_48 : contrib (h2Exp 0) (S6.mk 1 1 15 5 1 5) 0 = [] := by rfl
lemma contrib_h2Exp0_0_49 : contrib (h2Exp 0) (S6.mk 1 2 12 3 2 8) 0 = [(S6.mk 2 0 2 2 1 6, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_50 : contrib (h2Exp 0) (S6.mk 1 2 12 9 2 2) 0 = [(S6.mk 2 0 2 8 1 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_51 : contrib (h2Exp 0) (S6.mk 1 2 14 3 4 4) 0 = [(S6.mk 2 0 4 2 3 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_52 : contrib (h2Exp 0) (S6.mk 1 2 18 3 2 2) 0 = [(S6.mk 2 0 8 2 1 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_53 : contrib (h2Exp 0) (S6.mk 1 3 7 1 7 9) 0 = [] := by rfl
lemma contrib_h2Exp0_0_54 : contrib (h2Exp 0) (S6.mk 1 3 7 1 13 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_55 : contrib (h2Exp 0) (S6.mk 1 3 7 7 7 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_56 : contrib (h2Exp 0) (S6.mk 1 3 9 1 3 11) 0 = [] := by rfl
lemma contrib_h2Exp0_0_57 : contrib (h2Exp 0) (S6.mk 1 3 9 1 9 5) 0 = [] := by rfl
lemma contrib_h2Exp0_0_58 : contrib (h2Exp 0) (S6.mk 1 3 9 7 3 5) 0 = [] := by rfl
lemma contrib_h2Exp0_0_59 : contrib (h2Exp 0) (S6.mk 1 3 11 1 5 7) 0 = [(S6.mk 2 1 1 0 4 5, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_60 : contrib (h2Exp 0) (S6.mk 1 3 11 1 11 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_61 : contrib (h2Exp 0) (S6.mk 1 3 11 7 5 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_62 : contrib (h2Exp 0) (S6.mk 1 3 13 1 1 9) 0 = [(S6.mk 2 1 3 0 0 7, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_63 : contrib (h2Exp 0) (S6.mk 1 3 13 1 7 3) 0 = [(S6.mk 2 1 3 0 6 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_64 : contrib (h2Exp 0) (S6.mk 1 3 13 7 1 3) 0 = [(S6.mk 2 1 3 6 0 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_65 : contrib (h2Exp 0) (S6.mk 1 3 15 1 3 5) 0 = [(S6.mk 2 1 5 0 2 3, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_66 : contrib (h2Exp 0) (S6.mk 1 3 17 1 5 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_67 : contrib (h2Exp 0) (S6.mk 1 4 8 5 6 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_68 : contrib (h2Exp 0) (S6.mk 1 4 10 5 2 6) 0 = [(S6.mk 2 2 0 4 1 4, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_69 : contrib (h2Exp 0) (S6.mk 1 4 12 5 4 2) 0 = [(S6.mk 2 2 2 4 3 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_70 : contrib (h2Exp 0) (S6.mk 1 5 7 3 3 9) 0 = [] := by rfl
lemma contrib_h2Exp0_0_71 : contrib (h2Exp 0) (S6.mk 1 5 7 3 9 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_72 : contrib (h2Exp 0) (S6.mk 1 5 7 9 3 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_73 : contrib (h2Exp 0) (S6.mk 1 5 9 3 5 5) 0 = [(S6.mk 2 0 0 2 5 4, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_74 : contrib (h2Exp 0) (S6.mk 1 5 11 3 1 7) 0 = [(S6.mk 2 0 2 2 1 6, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 2 3 1 2 0 5, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_75 : contrib (h2Exp 0) (S6.mk 1 5 11 3 7 1) 0 = [(S6.mk 2 0 2 2 7 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_76 : contrib (h2Exp 0) (S6.mk 1 5 11 9 1 1) 0 = [(S6.mk 2 0 2 8 1 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_77 : contrib (h2Exp 0) (S6.mk 1 5 13 3 3 3) 0 = [(S6.mk 2 0 4 2 3 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 2 3 3 2 2 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_78 : contrib (h2Exp 0) (S6.mk 1 5 17 3 1 1) 0 = [(S6.mk 2 0 8 2 1 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_79 : contrib (h2Exp 0) (S6.mk 1 6 6 1 6 8) 0 = [] := by rfl
lemma contrib_h2Exp0_0_80 : contrib (h2Exp 0) (S6.mk 1 6 6 1 12 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_81 : contrib (h2Exp 0) (S6.mk 1 6 6 7 6 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_82 : contrib (h2Exp 0) (S6.mk 1 6 8 1 2 10) 0 = [] := by rfl
lemma contrib_h2Exp0_0_83 : contrib (h2Exp 0) (S6.mk 1 6 8 1 8 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_84 : contrib (h2Exp 0) (S6.mk 1 6 8 7 2 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_85 : contrib (h2Exp 0) (S6.mk 1 6 10 1 4 6) 0 = [(S6.mk 2 1 1 0 4 5, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 2 4 0 0 3 4, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_86 : contrib (h2Exp 0) (S6.mk 1 6 10 1 10 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_87 : contrib (h2Exp 0) (S6.mk 1 6 10 7 4 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_88 : contrib (h2Exp 0) (S6.mk 1 6 12 1 6 2) 0 = [(S6.mk 2 1 3 0 6 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 2 4 2 0 5 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_89 : contrib (h2Exp 0) (S6.mk 1 6 14 1 2 4) 0 = [(S6.mk 2 1 5 0 2 3, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 2 4 4 0 1 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_90 : contrib (h2Exp 0) (S6.mk 1 7 7 5 5 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_91 : contrib (h2Exp 0) (S6.mk 1 7 9 5 1 5) 0 = [(S6.mk 2 2 0 4 1 4, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_92 : contrib (h2Exp 0) (S6.mk 1 7 11 5 3 1) 0 = [(S6.mk 2 2 2 4 3 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_93 : contrib (h2Exp 0) (S6.mk 1 8 6 3 2 8) 0 = [] := by rfl
lemma contrib_h2Exp0_0_94 : contrib (h2Exp 0) (S6.mk 1 8 6 3 8 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_95 : contrib (h2Exp 0) (S6.mk 1 8 6 9 2 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_96 : contrib (h2Exp 0) (S6.mk 1 8 8 3 4 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_97 : contrib (h2Exp 0) (S6.mk 1 8 10 3 6 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_98 : contrib (h2Exp 0) (S6.mk 1 8 12 3 2 2) 0 = [(S6.mk 2 3 3 2 2 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 2 6 2 2 1 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_99 : contrib (h2Exp 0) (S6.mk 1 9 7 1 1 9) 0 = [] := by rfl
lemma contrib_h2Exp0_0_100 : contrib (h2Exp 0) (S6.mk 1 9 9 1 3 5) 0 = [(S6.mk 2 4 0 0 3 4, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_101 : contrib (h2Exp 0) (S6.mk 1 9 11 1 5 1) 0 = [(S6.mk 2 4 2 0 5 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_102 : contrib (h2Exp 0) (S6.mk 1 9 13 1 1 3) 0 = [(S6.mk 2 4 4 0 1 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 2 7 3 0 0 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_103 : contrib (h2Exp 0) (S6.mk 1 10 6 5 4 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_104 : contrib (h2Exp 0) (S6.mk 1 10 10 5 2 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_105 : contrib (h2Exp 0) (S6.mk 1 11 7 3 3 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_106 : contrib (h2Exp 0) (S6.mk 1 11 11 3 1 1) 0 = [(S6.mk 2 6 2 2 1 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_107 : contrib (h2Exp 0) (S6.mk 1 12 8 1 2 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_108 : contrib (h2Exp 0) (S6.mk 1 14 6 3 2 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_109 : contrib (h2Exp 0) (S6.mk 2 0 9 2 6 9) 0 = [] := by rfl
lemma contrib_h2Exp0_0_110 : contrib (h2Exp 0) (S6.mk 2 0 9 8 6 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_111 : contrib (h2Exp 0) (S6.mk 2 0 11 2 2 11) 0 = [] := by rfl
lemma contrib_h2Exp0_0_112 : contrib (h2Exp 0) (S6.mk 2 0 11 8 2 5) 0 = [] := by rfl
lemma contrib_h2Exp0_0_113 : contrib (h2Exp 0) (S6.mk 2 0 13 2 4 7) 0 = [] := by rfl
lemma contrib_h2Exp0_0_114 : contrib (h2Exp 0) (S6.mk 2 0 13 2 10 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_115 : contrib (h2Exp 0) (S6.mk 2 0 15 2 6 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_116 : contrib (h2Exp 0) (S6.mk 2 0 17 2 2 5) 0 = [] := by rfl
lemma contrib_h2Exp0_0_117 : contrib (h2Exp 0) (S6.mk 2 1 12 6 1 6) 0 = [] := by rfl
lemma contrib_h2Exp0_0_118 : contrib (h2Exp 0) (S6.mk 2 1 14 6 3 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_119 : contrib (h2Exp 0) (S6.mk 2 2 9 4 2 9) 0 = [] := by rfl
lemma contrib_h2Exp0_0_120 : contrib (h2Exp 0) (S6.mk 2 2 9 4 8 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_121 : contrib (h2Exp 0) (S6.mk 2 2 9 10 2 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_122 : contrib (h2Exp 0) (S6.mk 2 2 11 4 4 5) 0 = [(S6.mk 3 0 1 3 3 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_123 : contrib (h2Exp 0) (S6.mk 2 2 13 4 6 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_124 : contrib (h2Exp 0) (S6.mk 2 2 15 4 2 3) 0 = [(S6.mk 3 0 5 3 1 1, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_125 : contrib (h2Exp 0) (S6.mk 2 3 8 2 5 8) 0 = [(S6.mk 1 0 1 1 3 7, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_126 : contrib (h2Exp 0) (S6.mk 2 3 8 2 11 2) 0 = [(S6.mk 1 0 1 1 9 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_127 : contrib (h2Exp 0) (S6.mk 2 3 8 8 5 2) 0 = [(S6.mk 1 0 1 7 3 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_128 : contrib (h2Exp 0) (S6.mk 2 3 10 2 1 10) 0 = [(S6.mk 3 1 0 1 0 8, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_129 : contrib (h2Exp 0) (S6.mk 2 3 10 2 7 4) 0 = [(S6.mk 1 0 3 1 5 3, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 3 1 0 1 6 2, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_130 : contrib (h2Exp 0) (S6.mk 2 3 12 2 3 6) 0 = [(S6.mk 1 0 5 1 1 5, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 3 1 2 1 2 4, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_131 : contrib (h2Exp 0) (S6.mk 2 3 14 2 5 2) 0 = [(S6.mk 1 0 7 1 3 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 3 1 4 1 4 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_132 : contrib (h2Exp 0) (S6.mk 2 3 16 2 1 4) 0 = [(S6.mk 3 1 6 1 0 2, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_133 : contrib (h2Exp 0) (S6.mk 2 4 7 6 2 7) 0 = [(S6.mk 1 1 0 5 0 6, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_134 : contrib (h2Exp 0) (S6.mk 2 4 7 6 8 1) 0 = [(S6.mk 1 1 0 5 6 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_135 : contrib (h2Exp 0) (S6.mk 2 4 9 6 4 3) 0 = [(S6.mk 1 1 2 5 2 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_136 : contrib (h2Exp 0) (S6.mk 2 4 13 6 2 1) 0 = [(S6.mk 1 1 6 5 0 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_137 : contrib (h2Exp 0) (S6.mk 2 5 8 4 7 2) 0 = [(S6.mk 1 2 1 3 5 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_138 : contrib (h2Exp 0) (S6.mk 2 5 14 4 1 2) 0 = [(S6.mk 3 0 5 3 1 1, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 3 3 4 3 0 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_139 : contrib (h2Exp 0) (S6.mk 2 6 7 2 10 1) 0 = [(S6.mk 1 0 1 1 9 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 1 3 0 1 8 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_140 : contrib (h2Exp 0) (S6.mk 2 6 7 8 4 1) 0 = [(S6.mk 1 0 1 7 3 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 1 3 0 7 2 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_141 : contrib (h2Exp 0) (S6.mk 2 6 9 2 6 3) 0 = [(S6.mk 1 0 3 1 5 3, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 1 3 2 1 4 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 3 1 0 1 6 2, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_142 : contrib (h2Exp 0) (S6.mk 2 6 11 2 2 5) 0 = [(S6.mk 1 0 5 1 1 5, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 1 3 4 1 0 4, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 3 1 2 1 2 4, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 3 4 1 1 1 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_143 : contrib (h2Exp 0) (S6.mk 2 6 13 2 4 1) 0 = [(S6.mk 1 0 7 1 3 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 1 3 6 1 2 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 3 1 4 1 4 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_144 : contrib (h2Exp 0) (S6.mk 2 7 6 6 1 6) 0 = [(S6.mk 1 1 0 5 0 6, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_145 : contrib (h2Exp 0) (S6.mk 2 7 6 6 7 0) 0 = [(S6.mk 1 1 0 5 6 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_146 : contrib (h2Exp 0) (S6.mk 2 7 6 12 1 0) 0 = [(S6.mk 1 1 0 11 0 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_147 : contrib (h2Exp 0) (S6.mk 2 7 8 6 3 2) 0 = [(S6.mk 1 1 2 5 2 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 1 4 1 5 1 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_148 : contrib (h2Exp 0) (S6.mk 2 9 6 2 3 6) 0 = [(S6.mk 1 3 0 1 2 6, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_149 : contrib (h2Exp 0) (S6.mk 2 9 6 2 9 0) 0 = [(S6.mk 1 3 0 1 8 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_150 : contrib (h2Exp 0) (S6.mk 2 9 6 8 3 0) 0 = [(S6.mk 1 3 0 7 2 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_151 : contrib (h2Exp 0) (S6.mk 2 9 8 2 5 2) 0 = [(S6.mk 1 3 2 1 4 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 1 6 1 1 3 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_152 : contrib (h2Exp 0) (S6.mk 2 9 12 2 3 0) 0 = [(S6.mk 1 3 6 1 2 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_153 : contrib (h2Exp 0) (S6.mk 2 10 7 6 2 1) 0 = [(S6.mk 1 4 1 5 1 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 1 7 0 5 0 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_154 : contrib (h2Exp 0) (S6.mk 2 11 6 4 5 0) 0 = [(S6.mk 1 5 0 3 4 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_155 : contrib (h2Exp 0) (S6.mk 2 11 8 4 1 2) 0 = [(S6.mk 1 5 2 3 0 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_156 : contrib (h2Exp 0) (S6.mk 2 12 7 2 4 1) 0 = [(S6.mk 1 6 1 1 3 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 1 9 0 1 2 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_157 : contrib (h2Exp 0) (S6.mk 2 15 6 2 3 0) 0 = [(S6.mk 1 9 0 1 2 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_158 : contrib (h2Exp 0) (S6.mk 3 0 12 3 6 4) 0 = [(S6.mk 1 0 3 1 5 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_159 : contrib (h2Exp 0) (S6.mk 3 1 9 1 1 13) 0 = [] := by rfl
lemma contrib_h2Exp0_0_160 : contrib (h2Exp 0) (S6.mk 3 1 9 1 7 7) 0 = [] := by rfl
lemma contrib_h2Exp0_0_161 : contrib (h2Exp 0) (S6.mk 3 1 9 1 13 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_162 : contrib (h2Exp 0) (S6.mk 3 1 9 7 1 7) 0 = [(S6.mk 1 1 0 5 0 6, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_163 : contrib (h2Exp 0) (S6.mk 3 1 9 7 7 1) 0 = [(S6.mk 1 1 0 5 6 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_164 : contrib (h2Exp 0) (S6.mk 3 1 9 13 1 1) 0 = [(S6.mk 1 1 0 11 0 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_165 : contrib (h2Exp 0) (S6.mk 3 1 15 1 7 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_166 : contrib (h2Exp 0) (S6.mk 3 3 11 3 5 3) 0 = [(S6.mk 2 0 4 2 3 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 1 3 2 1 4 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 1 1 2 4 1, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_167 : contrib (h2Exp 0) (S6.mk 3 3 15 3 3 1) 0 = [(S6.mk 2 0 8 2 1 0, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 1 3 6 1 2 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_168 : contrib (h2Exp 0) (S6.mk 4 0 9 4 6 5) 0 = [(S6.mk 2 0 0 2 5 4, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_169 : contrib (h2Exp 0) (S6.mk 4 0 11 4 2 7) 0 = [(S6.mk 2 0 2 2 1 6, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_170 : contrib (h2Exp 0) (S6.mk 4 0 11 4 8 1) 0 = [(S6.mk 2 0 2 2 7 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_171 : contrib (h2Exp 0) (S6.mk 4 0 11 10 2 1) 0 = [(S6.mk 2 0 2 8 1 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_172 : contrib (h2Exp 0) (S6.mk 4 0 17 4 2 1) 0 = [(S6.mk 2 0 8 2 1 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_173 : contrib (h2Exp 0) (S6.mk 4 1 6 2 7 8) 0 = [] := by rfl
lemma contrib_h2Exp0_0_174 : contrib (h2Exp 0) (S6.mk 4 1 6 2 13 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_175 : contrib (h2Exp 0) (S6.mk 4 1 6 8 7 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_176 : contrib (h2Exp 0) (S6.mk 4 1 8 2 3 10) 0 = [] := by rfl
lemma contrib_h2Exp0_0_177 : contrib (h2Exp 0) (S6.mk 4 1 8 2 9 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_178 : contrib (h2Exp 0) (S6.mk 4 1 8 8 3 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_179 : contrib (h2Exp 0) (S6.mk 4 1 10 2 5 6) 0 = [(S6.mk 2 1 1 0 4 5, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_180 : contrib (h2Exp 0) (S6.mk 4 1 10 2 11 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_181 : contrib (h2Exp 0) (S6.mk 4 1 10 8 5 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_182 : contrib (h2Exp 0) (S6.mk 4 1 12 2 7 2) 0 = [(S6.mk 2 1 3 0 6 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_183 : contrib (h2Exp 0) (S6.mk 4 1 14 2 3 4) 0 = [(S6.mk 2 1 5 0 2 3, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_184 : contrib (h2Exp 0) (S6.mk 4 1 16 2 5 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_185 : contrib (h2Exp 0) (S6.mk 4 1 18 2 1 2) 0 = [(S6.mk 2 1 9 0 0 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_186 : contrib (h2Exp 0) (S6.mk 4 2 7 0 6 9) 0 = [] := by rfl
lemma contrib_h2Exp0_0_187 : contrib (h2Exp 0) (S6.mk 4 2 7 0 12 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_188 : contrib (h2Exp 0) (S6.mk 4 2 7 6 6 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_189 : contrib (h2Exp 0) (S6.mk 4 2 9 0 2 11) 0 = [] := by rfl
lemma contrib_h2Exp0_0_190 : contrib (h2Exp 0) (S6.mk 4 2 9 0 8 5) 0 = [] := by rfl
lemma contrib_h2Exp0_0_191 : contrib (h2Exp 0) (S6.mk 4 2 9 6 2 5) 0 = [(S6.mk 2 2 0 4 1 4, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_192 : contrib (h2Exp 0) (S6.mk 4 2 11 0 4 7) 0 = [] := by rfl
lemma contrib_h2Exp0_0_193 : contrib (h2Exp 0) (S6.mk 4 2 11 0 10 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_194 : contrib (h2Exp 0) (S6.mk 4 2 11 6 4 1) 0 = [(S6.mk 2 2 2 4 3 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_195 : contrib (h2Exp 0) (S6.mk 4 2 13 0 6 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_196 : contrib (h2Exp 0) (S6.mk 4 2 15 0 2 5) 0 = [] := by rfl
lemma contrib_h2Exp0_0_197 : contrib (h2Exp 0) (S6.mk 4 2 17 0 4 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_198 : contrib (h2Exp 0) (S6.mk 4 3 6 4 3 8) 0 = [] := by rfl
lemma contrib_h2Exp0_0_199 : contrib (h2Exp 0) (S6.mk 4 3 6 4 9 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_200 : contrib (h2Exp 0) (S6.mk 4 3 6 10 3 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_201 : contrib (h2Exp 0) (S6.mk 4 3 8 4 5 4) 0 = [(S6.mk 3 0 1 3 3 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_202 : contrib (h2Exp 0) (S6.mk 4 3 10 4 7 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_203 : contrib (h2Exp 0) (S6.mk 4 3 12 4 3 2) 0 = [(S6.mk 3 0 5 3 1 1, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 2 3 3 2 2 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 5 1 2 3 2 0, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_204 : contrib (h2Exp 0) (S6.mk 4 4 7 2 2 9) 0 = [(S6.mk 3 1 0 1 0 8, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_205 : contrib (h2Exp 0) (S6.mk 4 4 7 2 8 3) 0 = [(S6.mk 3 1 0 1 6 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_206 : contrib (h2Exp 0) (S6.mk 4 4 7 8 2 3) 0 = [(S6.mk 3 1 0 7 0 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_207 : contrib (h2Exp 0) (S6.mk 4 4 9 2 4 5) 0 = [(S6.mk 3 1 2 1 2 4, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 2 4 0 0 3 4, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_208 : contrib (h2Exp 0) (S6.mk 4 4 11 2 6 1) 0 = [(S6.mk 3 1 4 1 4 0, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 2 4 2 0 5 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_209 : contrib (h2Exp 0) (S6.mk 4 4 13 2 2 3) 0 = [(S6.mk 3 1 6 1 0 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 2 4 4 0 1 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 5 2 3 1 1 1, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_210 : contrib (h2Exp 0) (S6.mk 4 5 6 0 5 8) 0 = [] := by rfl
lemma contrib_h2Exp0_0_211 : contrib (h2Exp 0) (S6.mk 4 5 6 0 11 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_212 : contrib (h2Exp 0) (S6.mk 4 5 6 6 5 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_213 : contrib (h2Exp 0) (S6.mk 4 5 8 0 1 10) 0 = [] := by rfl
lemma contrib_h2Exp0_0_214 : contrib (h2Exp 0) (S6.mk 4 5 8 0 7 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_215 : contrib (h2Exp 0) (S6.mk 4 5 8 6 1 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_216 : contrib (h2Exp 0) (S6.mk 4 5 10 0 3 6) 0 = [] := by rfl
lemma contrib_h2Exp0_0_217 : contrib (h2Exp 0) (S6.mk 4 5 10 0 9 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_218 : contrib (h2Exp 0) (S6.mk 4 5 10 6 3 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_219 : contrib (h2Exp 0) (S6.mk 4 5 12 0 5 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_220 : contrib (h2Exp 0) (S6.mk 4 5 14 0 1 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_221 : contrib (h2Exp 0) (S6.mk 4 5 16 0 3 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_222 : contrib (h2Exp 0) (S6.mk 4 6 7 4 4 3) 0 = [(S6.mk 3 0 1 3 3 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 3 3 0 3 2 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_223 : contrib (h2Exp 0) (S6.mk 4 6 9 4 0 5) 0 = [(S6.mk 5 1 0 3 0 4, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_224 : contrib (h2Exp 0) (S6.mk 4 6 11 4 2 1) 0 = [(S6.mk 3 0 5 3 1 1, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 3 3 4 3 0 0, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 2 6 2 2 1 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 5 1 2 3 2 0, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_225 : contrib (h2Exp 0) (S6.mk 4 7 6 2 1 8) 0 = [(S6.mk 3 1 0 1 0 8, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_226 : contrib (h2Exp 0) (S6.mk 4 7 6 2 7 2) 0 = [(S6.mk 3 1 0 1 6 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_227 : contrib (h2Exp 0) (S6.mk 4 7 6 8 1 2) 0 = [(S6.mk 3 1 0 7 0 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_228 : contrib (h2Exp 0) (S6.mk 4 7 8 2 3 4) 0 = [(S6.mk 3 1 2 1 2 4, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 3 4 1 1 1 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_229 : contrib (h2Exp 0) (S6.mk 4 7 10 2 5 0) 0 = [(S6.mk 3 1 4 1 4 0, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_230 : contrib (h2Exp 0) (S6.mk 4 7 12 2 1 2) 0 = [(S6.mk 3 1 6 1 0 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 2 7 3 0 0 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 5 2 3 1 1 1, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 5 5 2 1 0 0, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_231 : contrib (h2Exp 0) (S6.mk 4 8 7 0 6 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_232 : contrib (h2Exp 0) (S6.mk 4 8 7 6 0 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_233 : contrib (h2Exp 0) (S6.mk 4 8 9 0 2 5) 0 = [] := by rfl
lemma contrib_h2Exp0_0_234 : contrib (h2Exp 0) (S6.mk 4 8 11 0 4 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_235 : contrib (h2Exp 0) (S6.mk 4 8 13 0 0 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_236 : contrib (h2Exp 0) (S6.mk 4 9 6 4 3 2) 0 = [(S6.mk 3 3 0 3 2 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_237 : contrib (h2Exp 0) (S6.mk 4 9 10 4 1 0) 0 = [(S6.mk 3 3 4 3 0 0, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_238 : contrib (h2Exp 0) (S6.mk 4 10 7 2 2 3) 0 = [(S6.mk 3 4 1 1 1 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 3 7 0 1 0 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_239 : contrib (h2Exp 0) (S6.mk 4 10 11 2 0 1) 0 = [(S6.mk 5 5 2 1 0 0, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_240 : contrib (h2Exp 0) (S6.mk 4 11 6 0 5 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_241 : contrib (h2Exp 0) (S6.mk 4 11 8 0 1 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_242 : contrib (h2Exp 0) (S6.mk 4 11 10 0 3 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_243 : contrib (h2Exp 0) (S6.mk 4 13 6 2 1 2) 0 = [(S6.mk 3 7 0 1 0 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_244 : contrib (h2Exp 0) (S6.mk 4 14 7 0 0 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_245 : contrib (h2Exp 0) (S6.mk 5 0 10 5 4 4) 0 = [(S6.mk 3 0 1 3 3 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_246 : contrib (h2Exp 0) (S6.mk 5 0 12 5 0 6) 0 = [] := by rfl
lemma contrib_h2Exp0_0_247 : contrib (h2Exp 0) (S6.mk 5 0 14 5 2 2) 0 = [(S6.mk 3 0 5 3 1 1, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_248 : contrib (h2Exp 0) (S6.mk 5 1 7 3 5 7) 0 = [(S6.mk 1 0 1 1 3 7, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_249 : contrib (h2Exp 0) (S6.mk 5 1 7 3 11 1) 0 = [(S6.mk 1 0 1 1 9 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_250 : contrib (h2Exp 0) (S6.mk 5 1 7 9 5 1) 0 = [(S6.mk 1 0 1 7 3 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_251 : contrib (h2Exp 0) (S6.mk 5 1 9 3 1 9) 0 = [(S6.mk 3 1 0 1 0 8, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_252 : contrib (h2Exp 0) (S6.mk 5 1 9 3 7 3) 0 = [(S6.mk 1 0 3 1 5 3, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 1 0 1 6 2, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_253 : contrib (h2Exp 0) (S6.mk 5 1 9 9 1 3) 0 = [(S6.mk 3 1 0 7 0 2, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_254 : contrib (h2Exp 0) (S6.mk 5 1 11 3 3 5) 0 = [(S6.mk 1 0 5 1 1 5, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 1 2 1 2 4, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_255 : contrib (h2Exp 0) (S6.mk 5 1 13 3 5 1) 0 = [(S6.mk 1 0 7 1 3 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 1 4 1 4 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_256 : contrib (h2Exp 0) (S6.mk 5 1 15 3 1 3) 0 = [(S6.mk 3 1 6 1 0 2, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_257 : contrib (h2Exp 0) (S6.mk 5 2 6 7 2 6) 0 = [(S6.mk 1 1 0 5 0 6, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_258 : contrib (h2Exp 0) (S6.mk 5 2 6 13 2 0) 0 = [(S6.mk 1 1 0 11 0 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_259 : contrib (h2Exp 0) (S6.mk 5 2 8 1 4 8) 0 = [(S6.mk 1 0 1 1 3 7, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_260 : contrib (h2Exp 0) (S6.mk 5 2 8 1 10 2) 0 = [(S6.mk 1 0 1 1 9 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_261 : contrib (h2Exp 0) (S6.mk 5 2 8 7 4 2) 0 = [(S6.mk 1 0 1 7 3 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 1 1 2 5 2 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_262 : contrib (h2Exp 0) (S6.mk 5 2 10 1 0 10) 0 = [] := by rfl
lemma contrib_h2Exp0_0_263 : contrib (h2Exp 0) (S6.mk 5 2 10 1 6 4) 0 = [(S6.mk 1 0 3 1 5 3, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 6 0 0 0 5 2, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_264 : contrib (h2Exp 0) (S6.mk 5 2 10 7 0 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_265 : contrib (h2Exp 0) (S6.mk 5 2 12 1 2 6) 0 = [(S6.mk 1 0 5 1 1 5, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 6 0 2 0 1 4, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_266 : contrib (h2Exp 0) (S6.mk 5 2 12 7 2 0) 0 = [(S6.mk 1 1 6 5 0 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_267 : contrib (h2Exp 0) (S6.mk 5 2 14 1 4 2) 0 = [(S6.mk 1 0 7 1 3 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 6 0 4 0 3 0, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_268 : contrib (h2Exp 0) (S6.mk 5 2 16 1 0 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_269 : contrib (h2Exp 0) (S6.mk 5 3 7 5 1 7) 0 = [(S6.mk 1 1 0 5 0 6, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_270 : contrib (h2Exp 0) (S6.mk 5 3 7 5 7 1) 0 = [(S6.mk 1 1 0 5 6 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 1 2 1 3 5 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 0 0 4 5 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_271 : contrib (h2Exp 0) (S6.mk 5 3 7 11 1 1) 0 = [(S6.mk 1 1 0 11 0 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_272 : contrib (h2Exp 0) (S6.mk 5 3 9 5 3 3) 0 = [(S6.mk 1 1 2 5 2 2, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 1 2 3 3 1 3, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 0 2 4 1 2, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 3 3 0 3 2 2, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_273 : contrib (h2Exp 0) (S6.mk 5 3 13 5 1 1) 0 = [(S6.mk 1 1 6 5 0 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 3 3 4 3 0 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_274 : contrib (h2Exp 0) (S6.mk 5 4 6 3 4 6) 0 = [(S6.mk 1 3 0 1 2 6, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_275 : contrib (h2Exp 0) (S6.mk 5 4 6 3 10 0) 0 = [(S6.mk 1 3 0 1 8 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_276 : contrib (h2Exp 0) (S6.mk 5 4 6 9 4 0) 0 = [(S6.mk 1 3 0 7 2 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_277 : contrib (h2Exp 0) (S6.mk 5 4 8 3 6 2) 0 = [(S6.mk 1 2 1 3 5 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 1 3 2 1 4 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 1 1 2 4 1, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_278 : contrib (h2Exp 0) (S6.mk 5 4 10 3 2 4) 0 = [(S6.mk 1 2 3 3 1 3, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 1 3 4 1 0 4, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 1 3 2 0 3, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 3 4 1 1 1 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 6 2 0 2 1 2, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_279 : contrib (h2Exp 0) (S6.mk 5 4 12 3 4 0) 0 = [(S6.mk 1 3 6 1 2 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_280 : contrib (h2Exp 0) (S6.mk 5 4 14 3 0 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_281 : contrib (h2Exp 0) (S6.mk 5 5 7 1 3 7) 0 = [(S6.mk 1 0 1 1 3 7, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 1 3 0 1 2 6, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 4 2 0 0 1 6, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_282 : contrib (h2Exp 0) (S6.mk 5 5 7 1 9 1) 0 = [(S6.mk 1 0 1 1 9 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 1 3 0 1 8 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 4 2 0 0 7 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_283 : contrib (h2Exp 0) (S6.mk 5 5 7 7 3 1) 0 = [(S6.mk 1 0 1 7 3 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 1 3 0 7 2 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 1 4 1 5 1 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 2 0 6 1 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_284 : contrib (h2Exp 0) (S6.mk 5 5 9 1 5 3) 0 = [(S6.mk 1 0 3 1 5 3, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 1 3 2 1 4 2, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 4 2 2 0 3 2, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 6 0 0 0 5 2, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_285 : contrib (h2Exp 0) (S6.mk 5 5 11 1 1 5) 0 = [(S6.mk 1 0 5 1 1 5, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 1 3 4 1 0 4, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 6 0 2 0 1 4, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 6 3 1 0 0 3, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_286 : contrib (h2Exp 0) (S6.mk 5 5 13 1 3 1) 0 = [(S6.mk 1 0 7 1 3 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 1 3 6 1 2 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 4 2 6 0 1 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 6 0 4 0 3 0, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_287 : contrib (h2Exp 0) (S6.mk 5 6 6 5 0 6) 0 = [(S6.mk 1 1 0 5 0 6, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_288 : contrib (h2Exp 0) (S6.mk 5 6 6 5 6 0) 0 = [(S6.mk 1 1 0 5 6 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 1 5 0 3 4 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 0 0 4 5 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_289 : contrib (h2Exp 0) (S6.mk 5 6 8 5 2 2) 0 = [(S6.mk 1 1 2 5 2 2, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 1 4 1 5 1 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 1 5 2 3 0 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 0 2 4 1 2, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 3 1 4 0 1, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_290 : contrib (h2Exp 0) (S6.mk 5 6 12 5 0 0) 0 = [(S6.mk 1 1 6 5 0 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_291 : contrib (h2Exp 0) (S6.mk 5 7 7 3 5 1) 0 = [(S6.mk 1 2 1 3 5 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 1 5 0 3 4 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 1 6 1 1 3 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 1 1 2 4 1, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 4 0 2 3 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_292 : contrib (h2Exp 0) (S6.mk 5 7 9 3 1 3) 0 = [(S6.mk 1 2 3 3 1 3, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 1 5 2 3 0 2, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 4 1 3 2 0 3, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 3 7 0 1 0 2, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 6 2 0 2 1 2, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_293 : contrib (h2Exp 0) (S6.mk 5 8 6 1 2 6) 0 = [(S6.mk 1 3 0 1 2 6, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 2 0 0 1 6, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_294 : contrib (h2Exp 0) (S6.mk 5 8 6 1 8 0) 0 = [(S6.mk 1 3 0 1 8 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 2 0 0 7 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_295 : contrib (h2Exp 0) (S6.mk 5 8 6 7 2 0) 0 = [(S6.mk 1 3 0 7 2 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 1 7 0 5 0 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 2 0 6 1 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_296 : contrib (h2Exp 0) (S6.mk 5 8 8 1 4 2) 0 = [(S6.mk 1 3 2 1 4 2, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 1 6 1 1 3 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 4 2 2 0 3 2, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 5 1 0 2 1, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_297 : contrib (h2Exp 0) (S6.mk 5 8 12 1 2 0) 0 = [(S6.mk 1 3 6 1 2 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 2 6 0 1 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_298 : contrib (h2Exp 0) (S6.mk 5 9 7 5 1 1) 0 = [(S6.mk 1 4 1 5 1 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 1 7 0 5 0 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 4 3 1 4 0 1, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_299 : contrib (h2Exp 0) (S6.mk 5 10 6 3 4 0) 0 = [(S6.mk 1 5 0 3 4 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 1 9 0 1 2 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 4 0 2 3 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_300 : contrib (h2Exp 0) (S6.mk 5 10 8 3 0 2) 0 = [(S6.mk 1 5 2 3 0 2, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_301 : contrib (h2Exp 0) (S6.mk 5 11 7 1 3 1) 0 = [(S6.mk 1 6 1 1 3 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 1 9 0 1 2 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 4 5 1 0 2 1, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 8 0 0 1 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_302 : contrib (h2Exp 0) (S6.mk 5 14 6 1 2 0) 0 = [(S6.mk 1 9 0 1 2 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 8 0 0 1 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_303 : contrib (h2Exp 0) (S6.mk 6 0 7 0 4 11) 0 = [] := by rfl
lemma contrib_h2Exp0_0_304 : contrib (h2Exp 0) (S6.mk 6 0 7 0 10 5) 0 = [] := by rfl
lemma contrib_h2Exp0_0_305 : contrib (h2Exp 0) (S6.mk 6 0 7 6 4 5) 0 = [] := by rfl
lemma contrib_h2Exp0_0_306 : contrib (h2Exp 0) (S6.mk 6 0 9 0 0 13) 0 = [] := by rfl
lemma contrib_h2Exp0_0_307 : contrib (h2Exp 0) (S6.mk 6 0 9 0 6 7) 0 = [] := by rfl
lemma contrib_h2Exp0_0_308 : contrib (h2Exp 0) (S6.mk 6 0 9 0 12 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_309 : contrib (h2Exp 0) (S6.mk 6 0 9 6 0 7) 0 = [] := by rfl
lemma contrib_h2Exp0_0_310 : contrib (h2Exp 0) (S6.mk 6 0 9 6 6 1) 0 = [(S6.mk 4 0 0 4 5 0, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_311 : contrib (h2Exp 0) (S6.mk 6 0 9 12 0 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_312 : contrib (h2Exp 0) (S6.mk 6 0 11 0 2 9) 0 = [] := by rfl
lemma contrib_h2Exp0_0_313 : contrib (h2Exp 0) (S6.mk 6 0 11 0 8 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_314 : contrib (h2Exp 0) (S6.mk 6 0 11 6 2 3) 0 = [(S6.mk 4 0 2 4 1 2, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_315 : contrib (h2Exp 0) (S6.mk 6 0 13 0 4 5) 0 = [] := by rfl
lemma contrib_h2Exp0_0_316 : contrib (h2Exp 0) (S6.mk 6 0 15 0 0 7) 0 = [] := by rfl
lemma contrib_h2Exp0_0_317 : contrib (h2Exp 0) (S6.mk 6 0 15 0 6 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_318 : contrib (h2Exp 0) (S6.mk 6 0 15 6 0 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_319 : contrib (h2Exp 0) (S6.mk 6 0 17 0 2 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_320 : contrib (h2Exp 0) (S6.mk 6 0 21 0 0 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_321 : contrib (h2Exp 0) (S6.mk 6 1 6 4 7 4) 0 = [(S6.mk 2 0 0 2 5 4, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_322 : contrib (h2Exp 0) (S6.mk 6 1 8 4 3 6) 0 = [(S6.mk 2 0 2 2 1 6, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_323 : contrib (h2Exp 0) (S6.mk 6 1 8 4 9 0) 0 = [(S6.mk 2 0 2 2 7 0, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_324 : contrib (h2Exp 0) (S6.mk 6 1 8 10 3 0) 0 = [(S6.mk 2 0 2 8 1 0, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_325 : contrib (h2Exp 0) (S6.mk 6 1 10 4 5 2) 0 = [(S6.mk 2 0 4 2 3 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 1 1 2 4 1, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_326 : contrib (h2Exp 0) (S6.mk 6 1 12 4 1 4) 0 = [(S6.mk 4 1 3 2 0 3, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_327 : contrib (h2Exp 0) (S6.mk 6 1 14 4 3 0) 0 = [(S6.mk 2 0 8 2 1 0, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_328 : contrib (h2Exp 0) (S6.mk 6 2 9 2 2 7) 0 = [(S6.mk 2 0 2 2 1 6, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 2 1 3 0 0 7, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 2 0 0 1 6, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_329 : contrib (h2Exp 0) (S6.mk 6 2 9 2 8 1) 0 = [(S6.mk 2 0 2 2 7 0, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 2 1 3 0 6 1, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 2 0 0 7 0, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_330 : contrib (h2Exp 0) (S6.mk 6 2 9 8 2 1) 0 = [(S6.mk 2 0 2 8 1 0, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 2 1 3 6 0 1, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 2 0 6 1 0, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_331 : contrib (h2Exp 0) (S6.mk 6 2 15 2 2 1) 0 = [(S6.mk 2 0 8 2 1 0, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 2 1 9 0 0 1, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 2 6 0 1 0, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_332 : contrib (h2Exp 0) (S6.mk 6 3 10 0 1 8) 0 = [(S6.mk 2 1 3 0 0 7, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_333 : contrib (h2Exp 0) (S6.mk 6 3 10 6 1 2) 0 = [(S6.mk 2 1 3 6 0 1, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 4 3 1 4 0 1, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 7 1 0 5 0 0, 7, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_334 : contrib (h2Exp 0) (S6.mk 6 3 16 0 1 2) 0 = [(S6.mk 2 1 9 0 0 1, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_335 : contrib (h2Exp 0) (S6.mk 6 4 11 4 0 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_336 : contrib (h2Exp 0) (S6.mk 6 5 8 2 1 6) 0 = [(S6.mk 2 0 2 2 1 6, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 2 3 1 2 0 5, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_337 : contrib (h2Exp 0) (S6.mk 6 5 8 8 1 0) 0 = [(S6.mk 2 0 2 8 1 0, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_338 : contrib (h2Exp 0) (S6.mk 6 5 14 2 1 0) 0 = [(S6.mk 2 0 8 2 1 0, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_339 : contrib (h2Exp 0) (S6.mk 6 6 9 0 0 7) 0 = [(S6.mk 2 1 3 0 0 7, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_340 : contrib (h2Exp 0) (S6.mk 6 6 9 6 0 1) 0 = [(S6.mk 2 1 3 6 0 1, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 7 1 0 5 0 0, 7, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_341 : contrib (h2Exp 0) (S6.mk 6 8 9 2 2 1) 0 = [(S6.mk 2 3 3 2 2 1, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 2 6 2 2 1 0, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 2 7 3 0 0 1, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 5 2 3 1 1 1, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 5 5 2 1 0 0, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 4 8 0 0 1 0, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 7 3 0 1 2 0, 7, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_342 : contrib (h2Exp 0) (S6.mk 7 0 6 1 6 8) 0 = [] := by rfl
lemma contrib_h2Exp0_0_343 : contrib (h2Exp 0) (S6.mk 7 0 6 1 12 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_344 : contrib (h2Exp 0) (S6.mk 7 0 6 7 6 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_345 : contrib (h2Exp 0) (S6.mk 7 0 8 1 2 10) 0 = [] := by rfl
lemma contrib_h2Exp0_0_346 : contrib (h2Exp 0) (S6.mk 7 0 8 1 8 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_347 : contrib (h2Exp 0) (S6.mk 7 0 8 7 2 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_348 : contrib (h2Exp 0) (S6.mk 7 0 10 1 4 6) 0 = [] := by rfl
lemma contrib_h2Exp0_0_349 : contrib (h2Exp 0) (S6.mk 7 0 10 1 10 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_350 : contrib (h2Exp 0) (S6.mk 7 0 10 7 4 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_351 : contrib (h2Exp 0) (S6.mk 7 0 12 1 0 8) 0 = [] := by rfl
lemma contrib_h2Exp0_0_352 : contrib (h2Exp 0) (S6.mk 7 0 12 1 6 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_353 : contrib (h2Exp 0) (S6.mk 7 0 12 7 0 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_354 : contrib (h2Exp 0) (S6.mk 7 0 14 1 2 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_355 : contrib (h2Exp 0) (S6.mk 7 0 16 1 4 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_356 : contrib (h2Exp 0) (S6.mk 7 1 9 5 1 5) 0 = [(S6.mk 5 1 0 3 0 4, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_357 : contrib (h2Exp 0) (S6.mk 7 1 11 5 3 1) 0 = [(S6.mk 3 0 5 3 1 1, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 5 1 2 3 2 0, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_358 : contrib (h2Exp 0) (S6.mk 7 2 6 3 2 8) 0 = [(S6.mk 3 1 0 1 0 8, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_359 : contrib (h2Exp 0) (S6.mk 7 2 6 3 8 2) 0 = [(S6.mk 3 1 0 1 6 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_360 : contrib (h2Exp 0) (S6.mk 7 2 6 9 2 2) 0 = [(S6.mk 3 1 0 7 0 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_361 : contrib (h2Exp 0) (S6.mk 7 2 8 3 4 4) 0 = [(S6.mk 3 0 1 3 3 3, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 3 1 2 1 2 4, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_362 : contrib (h2Exp 0) (S6.mk 7 2 10 3 6 0) 0 = [(S6.mk 3 1 4 1 4 0, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_363 : contrib (h2Exp 0) (S6.mk 7 2 12 3 2 2) 0 = [(S6.mk 3 0 5 3 1 1, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 3 1 6 1 0 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 5 2 3 1 1 1, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 8 0 2 2 1 0, 8, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_364 : contrib (h2Exp 0) (S6.mk 7 3 7 1 1 9) 0 = [(S6.mk 3 1 0 1 0 8, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_365 : contrib (h2Exp 0) (S6.mk 7 3 9 1 3 5) 0 = [(S6.mk 3 1 2 1 2 4, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 6 0 2 0 1 4, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_366 : contrib (h2Exp 0) (S6.mk 7 3 11 1 5 1) 0 = [(S6.mk 3 1 4 1 4 0, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 6 0 4 0 3 0, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_367 : contrib (h2Exp 0) (S6.mk 7 3 13 1 1 3) 0 = [(S6.mk 3 1 6 1 0 2, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 8 1 3 0 0 1, 8, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_368 : contrib (h2Exp 0) (S6.mk 7 4 6 5 4 2) 0 = [(S6.mk 3 3 0 3 2 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_369 : contrib (h2Exp 0) (S6.mk 7 4 10 5 2 0) 0 = [(S6.mk 3 3 4 3 0 0, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_370 : contrib (h2Exp 0) (S6.mk 7 5 11 3 1 1) 0 = [(S6.mk 3 0 5 3 1 1, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 3 3 4 3 0 0, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 5 5 2 1 0 0, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 8 0 2 2 1 0, 8, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_371 : contrib (h2Exp 0) (S6.mk 7 6 6 1 6 2) 0 = [(S6.mk 3 1 0 1 6 2, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 6 0 0 0 5 2, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_372 : contrib (h2Exp 0) (S6.mk 7 6 8 1 2 4) 0 = [(S6.mk 3 1 2 1 2 4, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 3 4 1 1 1 3, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 6 0 2 0 1 4, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 6 3 1 0 0 3, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_373 : contrib (h2Exp 0) (S6.mk 8 0 7 2 4 7) 0 = [(S6.mk 1 0 1 1 3 7, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_374 : contrib (h2Exp 0) (S6.mk 8 0 7 2 10 1) 0 = [(S6.mk 1 0 1 1 9 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_375 : contrib (h2Exp 0) (S6.mk 8 0 7 8 4 1) 0 = [(S6.mk 1 0 1 7 3 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_376 : contrib (h2Exp 0) (S6.mk 8 1 6 6 1 6) 0 = [(S6.mk 1 1 0 5 0 6, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_377 : contrib (h2Exp 0) (S6.mk 8 1 6 6 7 0) 0 = [(S6.mk 1 1 0 5 6 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 0 0 4 5 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_378 : contrib (h2Exp 0) (S6.mk 8 1 6 12 1 0) 0 = [(S6.mk 1 1 0 11 0 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_379 : contrib (h2Exp 0) (S6.mk 8 1 8 6 3 2) 0 = [(S6.mk 1 1 2 5 2 2, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 0 2 4 1 2, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_380 : contrib (h2Exp 0) (S6.mk 8 1 12 6 1 0) 0 = [(S6.mk 1 1 6 5 0 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_381 : contrib (h2Exp 0) (S6.mk 8 3 6 2 3 6) 0 = [(S6.mk 1 3 0 1 2 6, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 2 0 0 1 6, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_382 : contrib (h2Exp 0) (S6.mk 8 3 6 2 9 0) 0 = [(S6.mk 1 3 0 1 8 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 2 0 0 7 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_383 : contrib (h2Exp 0) (S6.mk 8 3 6 8 3 0) 0 = [(S6.mk 1 3 0 7 2 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 2 0 6 1 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_384 : contrib (h2Exp 0) (S6.mk 8 5 6 4 5 0) 0 = [(S6.mk 1 5 0 3 4 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 0 0 4 5 0, 4, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 4 0 2 3 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_385 : contrib (h2Exp 0) (S6.mk 8 5 8 4 1 2) 0 = [(S6.mk 1 5 2 3 0 2, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 0 2 4 1 2, 4, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 3 1 4 0 1, 4, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_386 : contrib (h2Exp 0) (S6.mk 10 0 7 4 4 3) 0 = [(S6.mk 3 0 1 3 3 3, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_387 : contrib (h2Exp 0) (S6.mk 10 0 9 4 0 5) 0 = [] := by rfl
lemma contrib_h2Exp0_0_388 : contrib (h2Exp 0) (S6.mk 10 0 11 4 2 1) 0 = [(S6.mk 3 0 5 3 1 1, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 8 0 2 2 1 0, 8, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_389 : contrib (h2Exp 0) (S6.mk 10 1 6 2 1 8) 0 = [(S6.mk 3 1 0 1 0 8, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_390 : contrib (h2Exp 0) (S6.mk 10 1 6 2 7 2) 0 = [(S6.mk 3 1 0 1 6 2, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 6 0 0 0 5 2, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_391 : contrib (h2Exp 0) (S6.mk 10 1 6 8 1 2) 0 = [(S6.mk 3 1 0 7 0 2, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_392 : contrib (h2Exp 0) (S6.mk 10 1 8 2 3 4) 0 = [(S6.mk 3 1 2 1 2 4, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 6 0 2 0 1 4, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_393 : contrib (h2Exp 0) (S6.mk 10 1 10 2 5 0) 0 = [(S6.mk 3 1 4 1 4 0, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 6 0 4 0 3 0, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_394 : contrib (h2Exp 0) (S6.mk 10 1 12 2 1 2) 0 = [(S6.mk 3 1 6 1 0 2, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 8 1 3 0 0 1, 8, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_395 : contrib (h2Exp 0) (S6.mk 10 2 7 0 0 9) 0 = [] := by rfl
lemma contrib_h2Exp0_0_396 : contrib (h2Exp 0) (S6.mk 10 2 7 0 6 3) 0 = [(S6.mk 6 0 0 0 5 2, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_397 : contrib (h2Exp 0) (S6.mk 10 2 7 6 0 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_398 : contrib (h2Exp 0) (S6.mk 10 2 9 0 2 5) 0 = [(S6.mk 6 0 2 0 1 4, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_399 : contrib (h2Exp 0) (S6.mk 10 2 11 0 4 1) 0 = [(S6.mk 6 0 4 0 3 0, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_400 : contrib (h2Exp 0) (S6.mk 10 3 6 4 3 2) 0 = [(S6.mk 3 3 0 3 2 2, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 6 2 0 2 1 2, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_401 : contrib (h2Exp 0) (S6.mk 10 3 10 4 1 0) 0 = [(S6.mk 3 3 4 3 0 0, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_402 : contrib (h2Exp 0) (S6.mk 10 4 7 2 2 3) 0 = [(S6.mk 3 4 1 1 1 3, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 6 2 0 2 1 2, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 6 3 1 0 0 3, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 9 1 0 1 0 2, 9, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_403 : contrib (h2Exp 0) (S6.mk 10 4 11 2 0 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_404 : contrib (h2Exp 0) (S6.mk 10 5 6 0 5 2) 0 = [(S6.mk 6 0 0 0 5 2, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_405 : contrib (h2Exp 0) (S6.mk 10 5 8 0 1 4) 0 = [(S6.mk 6 0 2 0 1 4, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 6 3 1 0 0 3, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_406 : contrib (h2Exp 0) (S6.mk 10 5 10 0 3 0) 0 = [(S6.mk 6 0 4 0 3 0, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_407 : contrib (h2Exp 0) (S6.mk 10 7 6 2 1 2) 0 = [(S6.mk 3 7 0 1 0 2, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 6 2 0 2 1 2, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 9 1 0 1 0 2, 9, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_408 : contrib (h2Exp 0) (S6.mk 10 8 7 0 0 3) 0 = [(S6.mk 6 3 1 0 0 3, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_409 : contrib (h2Exp 0) (S6.mk 11 0 6 5 0 6) 0 = [] := by rfl
lemma contrib_h2Exp0_0_410 : contrib (h2Exp 0) (S6.mk 11 0 6 5 6 0) 0 = [(S6.mk 4 0 0 4 5 0, 4, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_411 : contrib (h2Exp 0) (S6.mk 11 0 6 11 0 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_412 : contrib (h2Exp 0) (S6.mk 11 1 7 3 5 1) 0 = [(S6.mk 4 1 1 2 4 1, 4, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 7 0 1 1 3 1, 7, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_413 : contrib (h2Exp 0) (S6.mk 11 1 9 3 1 3) 0 = [(S6.mk 4 1 3 2 0 3, 4, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 9 1 0 1 0 2, 9, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_414 : contrib (h2Exp 0) (S6.mk 11 2 6 1 2 6) 0 = [(S6.mk 4 2 0 0 1 6, 4, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_415 : contrib (h2Exp 0) (S6.mk 11 2 6 1 8 0) 0 = [(S6.mk 4 2 0 0 7 0, 4, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_416 : contrib (h2Exp 0) (S6.mk 11 2 6 7 2 0) 0 = [(S6.mk 4 2 0 6 1 0, 4, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 7 1 0 5 0 0, 7, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_417 : contrib (h2Exp 0) (S6.mk 11 2 8 1 4 2) 0 = [(S6.mk 4 2 2 0 3 2, 4, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 7 0 1 1 3 1, 7, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_418 : contrib (h2Exp 0) (S6.mk 11 2 10 1 0 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_419 : contrib (h2Exp 0) (S6.mk 11 2 12 1 2 0) 0 = [(S6.mk 4 2 6 0 1 0, 4, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_420 : contrib (h2Exp 0) (S6.mk 11 3 7 5 1 1) 0 = [(S6.mk 4 3 1 4 0 1, 4, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 7 1 0 5 0 0, 7, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_421 : contrib (h2Exp 0) (S6.mk 11 4 8 3 0 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_422 : contrib (h2Exp 0) (S6.mk 11 5 7 1 3 1) 0 = [(S6.mk 4 5 1 0 2 1, 4, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 7 0 1 1 3 1, 7, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 7 3 0 1 2 0, 7, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 10 2 0 0 1 0, 10, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_423 : contrib (h2Exp 0) (S6.mk 11 6 6 5 0 0) 0 = [(S6.mk 7 1 0 5 0 0, 7, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_424 : contrib (h2Exp 0) (S6.mk 11 8 6 1 2 0) 0 = [(S6.mk 4 8 0 0 1 0, 4, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 7 3 0 1 2 0, 7, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 10 2 0 0 1 0, 10, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_425 : contrib (h2Exp 0) (S6.mk 12 0 1 0 4 11) 0 = [] := by rfl
lemma contrib_h2Exp0_0_426 : contrib (h2Exp 0) (S6.mk 12 0 1 0 10 5) 0 = [] := by rfl
lemma contrib_h2Exp0_0_427 : contrib (h2Exp 0) (S6.mk 12 0 1 6 4 5) 0 = [] := by rfl
lemma contrib_h2Exp0_0_428 : contrib (h2Exp 0) (S6.mk 12 0 3 0 0 13) 0 = [] := by rfl
lemma contrib_h2Exp0_0_429 : contrib (h2Exp 0) (S6.mk 12 0 3 0 6 7) 0 = [] := by rfl
lemma contrib_h2Exp0_0_430 : contrib (h2Exp 0) (S6.mk 12 0 3 0 12 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_431 : contrib (h2Exp 0) (S6.mk 12 0 3 6 0 7) 0 = [] := by rfl
lemma contrib_h2Exp0_0_432 : contrib (h2Exp 0) (S6.mk 12 0 3 6 6 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_433 : contrib (h2Exp 0) (S6.mk 12 0 3 12 0 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_434 : contrib (h2Exp 0) (S6.mk 12 0 5 0 2 9) 0 = [] := by rfl
lemma contrib_h2Exp0_0_435 : contrib (h2Exp 0) (S6.mk 12 0 5 0 8 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_436 : contrib (h2Exp 0) (S6.mk 12 0 5 6 2 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_437 : contrib (h2Exp 0) (S6.mk 12 0 7 0 4 5) 0 = [] := by rfl
lemma contrib_h2Exp0_0_438 : contrib (h2Exp 0) (S6.mk 12 0 9 0 0 7) 0 = [] := by rfl
lemma contrib_h2Exp0_0_439 : contrib (h2Exp 0) (S6.mk 12 0 9 0 6 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_440 : contrib (h2Exp 0) (S6.mk 12 0 9 6 0 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_441 : contrib (h2Exp 0) (S6.mk 12 0 11 0 2 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_442 : contrib (h2Exp 0) (S6.mk 12 0 15 0 0 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_443 : contrib (h2Exp 0) (S6.mk 12 1 0 4 1 10) 0 = [] := by rfl
lemma contrib_h2Exp0_0_444 : contrib (h2Exp 0) (S6.mk 12 1 0 4 7 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_445 : contrib (h2Exp 0) (S6.mk 12 1 2 4 3 6) 0 = [] := by rfl
lemma contrib_h2Exp0_0_446 : contrib (h2Exp 0) (S6.mk 12 1 2 4 9 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_447 : contrib (h2Exp 0) (S6.mk 12 1 2 10 3 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_448 : contrib (h2Exp 0) (S6.mk 12 1 4 4 5 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_449 : contrib (h2Exp 0) (S6.mk 12 1 6 4 1 4) 0 = [(S6.mk 5 1 0 3 0 4, 5, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_450 : contrib (h2Exp 0) (S6.mk 12 1 8 4 3 0) 0 = [(S6.mk 5 1 2 3 2 0, 5, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 8 0 2 2 1 0, 8, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_451 : contrib (h2Exp 0) (S6.mk 12 2 1 2 0 11) 0 = [] := by rfl
lemma contrib_h2Exp0_0_452 : contrib (h2Exp 0) (S6.mk 12 2 3 2 2 7) 0 = [] := by rfl
lemma contrib_h2Exp0_0_453 : contrib (h2Exp 0) (S6.mk 12 2 3 2 8 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_454 : contrib (h2Exp 0) (S6.mk 12 2 3 8 2 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_455 : contrib (h2Exp 0) (S6.mk 12 2 5 2 4 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_456 : contrib (h2Exp 0) (S6.mk 12 2 9 2 2 1) 0 = [(S6.mk 5 2 3 1 1 1, 5, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 8 0 2 2 1 0, 8, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ)))), (S6.mk 8 1 3 0 0 1, 8, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 10 2 0 0 1 0, 10, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_457 : contrib (h2Exp 0) (S6.mk 12 3 0 0 3 10) 0 = [] := by rfl
lemma contrib_h2Exp0_0_458 : contrib (h2Exp 0) (S6.mk 12 3 0 0 9 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_459 : contrib (h2Exp 0) (S6.mk 12 3 0 6 3 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_460 : contrib (h2Exp 0) (S6.mk 12 3 2 0 5 6) 0 = [] := by rfl
lemma contrib_h2Exp0_0_461 : contrib (h2Exp 0) (S6.mk 12 3 2 0 11 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_462 : contrib (h2Exp 0) (S6.mk 12 3 2 6 5 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_463 : contrib (h2Exp 0) (S6.mk 12 3 4 0 1 8) 0 = [] := by rfl
lemma contrib_h2Exp0_0_464 : contrib (h2Exp 0) (S6.mk 12 3 4 0 7 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_465 : contrib (h2Exp 0) (S6.mk 12 3 4 6 1 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_466 : contrib (h2Exp 0) (S6.mk 12 3 6 0 3 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_467 : contrib (h2Exp 0) (S6.mk 12 3 8 0 5 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_468 : contrib (h2Exp 0) (S6.mk 12 3 10 0 1 2) 0 = [(S6.mk 8 1 3 0 0 1, 8, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_469 : contrib (h2Exp 0) (S6.mk 12 4 1 4 2 5) 0 = [] := by rfl
lemma contrib_h2Exp0_0_470 : contrib (h2Exp 0) (S6.mk 12 4 3 4 4 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_471 : contrib (h2Exp 0) (S6.mk 12 4 5 4 0 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_472 : contrib (h2Exp 0) (S6.mk 12 5 0 2 5 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_473 : contrib (h2Exp 0) (S6.mk 12 5 2 2 1 6) 0 = [] := by rfl
lemma contrib_h2Exp0_0_474 : contrib (h2Exp 0) (S6.mk 12 5 2 2 7 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_475 : contrib (h2Exp 0) (S6.mk 12 5 2 8 1 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_476 : contrib (h2Exp 0) (S6.mk 12 5 4 2 3 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_477 : contrib (h2Exp 0) (S6.mk 12 5 8 2 1 0) 0 = [(S6.mk 5 5 2 1 0 0, 5, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 8 0 2 2 1 0, 8, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_478 : contrib (h2Exp 0) (S6.mk 12 6 1 0 4 5) 0 = [] := by rfl
lemma contrib_h2Exp0_0_479 : contrib (h2Exp 0) (S6.mk 12 6 3 0 0 7) 0 = [] := by rfl
lemma contrib_h2Exp0_0_480 : contrib (h2Exp 0) (S6.mk 12 6 3 0 6 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_481 : contrib (h2Exp 0) (S6.mk 12 6 3 6 0 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_482 : contrib (h2Exp 0) (S6.mk 12 6 5 0 2 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_483 : contrib (h2Exp 0) (S6.mk 12 6 9 0 0 1) 0 = [(S6.mk 8 1 3 0 0 1, 8, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_484 : contrib (h2Exp 0) (S6.mk 12 7 0 4 1 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_485 : contrib (h2Exp 0) (S6.mk 12 7 2 4 3 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_486 : contrib (h2Exp 0) (S6.mk 12 8 1 2 0 5) 0 = [] := by rfl
lemma contrib_h2Exp0_0_487 : contrib (h2Exp 0) (S6.mk 12 8 3 2 2 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_488 : contrib (h2Exp 0) (S6.mk 12 9 0 0 3 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_489 : contrib (h2Exp 0) (S6.mk 12 9 2 0 5 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_490 : contrib (h2Exp 0) (S6.mk 12 9 4 0 1 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_491 : contrib (h2Exp 0) (S6.mk 12 11 2 2 1 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_492 : contrib (h2Exp 0) (S6.mk 12 12 3 0 0 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_493 : contrib (h2Exp 0) (S6.mk 13 0 0 1 6 8) 0 = [] := by rfl
lemma contrib_h2Exp0_0_494 : contrib (h2Exp 0) (S6.mk 13 0 0 1 12 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_495 : contrib (h2Exp 0) (S6.mk 13 0 0 7 0 8) 0 = [] := by rfl
lemma contrib_h2Exp0_0_496 : contrib (h2Exp 0) (S6.mk 13 0 0 7 6 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_497 : contrib (h2Exp 0) (S6.mk 13 0 2 1 2 10) 0 = [] := by rfl
lemma contrib_h2Exp0_0_498 : contrib (h2Exp 0) (S6.mk 13 0 2 1 8 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_499 : contrib (h2Exp 0) (S6.mk 13 0 2 7 2 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_500 : contrib (h2Exp 0) (S6.mk 13 0 4 1 4 6) 0 = [] := by rfl
lemma contrib_h2Exp0_0_501 : contrib (h2Exp 0) (S6.mk 13 0 4 1 10 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_502 : contrib (h2Exp 0) (S6.mk 13 0 4 7 4 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_503 : contrib (h2Exp 0) (S6.mk 13 0 6 1 0 8) 0 = [] := by rfl
lemma contrib_h2Exp0_0_504 : contrib (h2Exp 0) (S6.mk 13 0 6 1 6 2) 0 = [(S6.mk 6 0 0 0 5 2, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_505 : contrib (h2Exp 0) (S6.mk 13 0 6 7 0 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_506 : contrib (h2Exp 0) (S6.mk 13 0 8 1 2 4) 0 = [(S6.mk 6 0 2 0 1 4, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_507 : contrib (h2Exp 0) (S6.mk 13 0 10 1 4 0) 0 = [(S6.mk 6 0 4 0 3 0, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_508 : contrib (h2Exp 0) (S6.mk 13 0 12 1 0 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_509 : contrib (h2Exp 0) (S6.mk 13 1 1 5 5 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_510 : contrib (h2Exp 0) (S6.mk 13 1 3 5 1 5) 0 = [] := by rfl
lemma contrib_h2Exp0_0_511 : contrib (h2Exp 0) (S6.mk 13 1 5 5 3 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_512 : contrib (h2Exp 0) (S6.mk 13 2 0 3 2 8) 0 = [] := by rfl
lemma contrib_h2Exp0_0_513 : contrib (h2Exp 0) (S6.mk 13 2 0 3 8 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_514 : contrib (h2Exp 0) (S6.mk 13 2 0 9 2 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_515 : contrib (h2Exp 0) (S6.mk 13 2 2 3 4 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_516 : contrib (h2Exp 0) (S6.mk 13 2 4 3 0 6) 0 = [] := by rfl
lemma contrib_h2Exp0_0_517 : contrib (h2Exp 0) (S6.mk 13 2 4 3 6 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_518 : contrib (h2Exp 0) (S6.mk 13 2 4 9 0 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_519 : contrib (h2Exp 0) (S6.mk 13 2 6 3 2 2) 0 = [(S6.mk 6 2 0 2 1 2, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 9 1 0 1 0 2, 9, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_520 : contrib (h2Exp 0) (S6.mk 13 2 10 3 0 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_521 : contrib (h2Exp 0) (S6.mk 13 3 1 1 1 9) 0 = [] := by rfl
lemma contrib_h2Exp0_0_522 : contrib (h2Exp 0) (S6.mk 13 3 1 1 7 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_523 : contrib (h2Exp 0) (S6.mk 13 3 1 7 1 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_524 : contrib (h2Exp 0) (S6.mk 13 3 3 1 3 5) 0 = [] := by rfl
lemma contrib_h2Exp0_0_525 : contrib (h2Exp 0) (S6.mk 13 3 5 1 5 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_526 : contrib (h2Exp 0) (S6.mk 13 3 7 1 1 3) 0 = [(S6.mk 6 3 1 0 0 3, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 9 1 0 1 0 2, 9, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_527 : contrib (h2Exp 0) (S6.mk 13 4 0 5 4 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_528 : contrib (h2Exp 0) (S6.mk 13 4 2 5 0 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_529 : contrib (h2Exp 0) (S6.mk 13 4 4 5 2 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_530 : contrib (h2Exp 0) (S6.mk 13 5 1 3 3 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_531 : contrib (h2Exp 0) (S6.mk 13 5 5 3 1 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_532 : contrib (h2Exp 0) (S6.mk 13 6 0 1 0 8) 0 = [] := by rfl
lemma contrib_h2Exp0_0_533 : contrib (h2Exp 0) (S6.mk 13 6 0 1 6 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_534 : contrib (h2Exp 0) (S6.mk 13 6 0 7 0 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_535 : contrib (h2Exp 0) (S6.mk 13 6 2 1 2 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_536 : contrib (h2Exp 0) (S6.mk 13 6 4 1 4 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_537 : contrib (h2Exp 0) (S6.mk 13 6 6 1 0 2) 0 = [(S6.mk 9 1 0 1 0 2, 9, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_538 : contrib (h2Exp 0) (S6.mk 13 8 0 3 2 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_539 : contrib (h2Exp 0) (S6.mk 13 8 4 3 0 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_540 : contrib (h2Exp 0) (S6.mk 13 9 1 1 1 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_541 : contrib (h2Exp 0) (S6.mk 13 12 0 1 0 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_542 : contrib (h2Exp 0) (S6.mk 14 0 1 2 4 7) 0 = [] := by rfl
lemma contrib_h2Exp0_0_543 : contrib (h2Exp 0) (S6.mk 14 0 1 2 10 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_544 : contrib (h2Exp 0) (S6.mk 14 0 1 8 4 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_545 : contrib (h2Exp 0) (S6.mk 14 0 3 2 0 9) 0 = [] := by rfl
lemma contrib_h2Exp0_0_546 : contrib (h2Exp 0) (S6.mk 14 0 3 2 6 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_547 : contrib (h2Exp 0) (S6.mk 14 0 3 8 0 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_548 : contrib (h2Exp 0) (S6.mk 14 0 5 2 2 5) 0 = [] := by rfl
lemma contrib_h2Exp0_0_549 : contrib (h2Exp 0) (S6.mk 14 0 7 2 4 1) 0 = [(S6.mk 7 0 1 1 3 1, 7, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_550 : contrib (h2Exp 0) (S6.mk 14 0 9 2 0 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_551 : contrib (h2Exp 0) (S6.mk 14 1 0 0 1 12) 0 = [] := by rfl
lemma contrib_h2Exp0_0_552 : contrib (h2Exp 0) (S6.mk 14 1 0 0 7 6) 0 = [] := by rfl
lemma contrib_h2Exp0_0_553 : contrib (h2Exp 0) (S6.mk 14 1 0 0 13 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_554 : contrib (h2Exp 0) (S6.mk 14 1 0 6 1 6) 0 = [] := by rfl
lemma contrib_h2Exp0_0_555 : contrib (h2Exp 0) (S6.mk 14 1 0 6 7 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_556 : contrib (h2Exp 0) (S6.mk 14 1 0 12 1 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_557 : contrib (h2Exp 0) (S6.mk 14 1 2 0 3 8) 0 = [] := by rfl
lemma contrib_h2Exp0_0_558 : contrib (h2Exp 0) (S6.mk 14 1 2 0 9 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_559 : contrib (h2Exp 0) (S6.mk 14 1 2 6 3 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_560 : contrib (h2Exp 0) (S6.mk 14 1 4 0 5 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_561 : contrib (h2Exp 0) (S6.mk 14 1 6 0 1 6) 0 = [] := by rfl
lemma contrib_h2Exp0_0_562 : contrib (h2Exp 0) (S6.mk 14 1 6 0 7 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_563 : contrib (h2Exp 0) (S6.mk 14 1 6 6 1 0) 0 = [(S6.mk 7 1 0 5 0 0, 7, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_564 : contrib (h2Exp 0) (S6.mk 14 1 8 0 3 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_565 : contrib (h2Exp 0) (S6.mk 14 1 12 0 1 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_566 : contrib (h2Exp 0) (S6.mk 14 2 1 4 0 7) 0 = [] := by rfl
lemma contrib_h2Exp0_0_567 : contrib (h2Exp 0) (S6.mk 14 2 1 4 6 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_568 : contrib (h2Exp 0) (S6.mk 14 2 1 10 0 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_569 : contrib (h2Exp 0) (S6.mk 14 2 3 4 2 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_570 : contrib (h2Exp 0) (S6.mk 14 2 7 4 0 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_571 : contrib (h2Exp 0) (S6.mk 14 3 0 2 3 6) 0 = [] := by rfl
lemma contrib_h2Exp0_0_572 : contrib (h2Exp 0) (S6.mk 14 3 0 2 9 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_573 : contrib (h2Exp 0) (S6.mk 14 3 0 8 3 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_574 : contrib (h2Exp 0) (S6.mk 14 3 2 2 5 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_575 : contrib (h2Exp 0) (S6.mk 14 3 4 2 1 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_576 : contrib (h2Exp 0) (S6.mk 14 3 6 2 3 0) 0 = [(S6.mk 7 3 0 1 2 0, 7, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 10 2 0 0 1 0, 10, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_577 : contrib (h2Exp 0) (S6.mk 14 4 1 0 2 7) 0 = [] := by rfl
lemma contrib_h2Exp0_0_578 : contrib (h2Exp 0) (S6.mk 14 4 1 0 8 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_579 : contrib (h2Exp 0) (S6.mk 14 4 1 6 2 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_580 : contrib (h2Exp 0) (S6.mk 14 4 3 0 4 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_581 : contrib (h2Exp 0) (S6.mk 14 4 5 0 0 5) 0 = [] := by rfl
lemma contrib_h2Exp0_0_582 : contrib (h2Exp 0) (S6.mk 14 4 7 0 2 1) 0 = [(S6.mk 10 2 0 0 1 0, 10, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (3 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_583 : contrib (h2Exp 0) (S6.mk 14 5 0 4 5 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_584 : contrib (h2Exp 0) (S6.mk 14 5 2 4 1 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_585 : contrib (h2Exp 0) (S6.mk 14 6 1 2 4 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_586 : contrib (h2Exp 0) (S6.mk 14 6 3 2 0 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_587 : contrib (h2Exp 0) (S6.mk 14 7 0 0 1 6) 0 = [] := by rfl
lemma contrib_h2Exp0_0_588 : contrib (h2Exp 0) (S6.mk 14 7 0 0 7 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_589 : contrib (h2Exp 0) (S6.mk 14 7 0 6 1 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_590 : contrib (h2Exp 0) (S6.mk 14 7 2 0 3 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_591 : contrib (h2Exp 0) (S6.mk 14 7 6 0 1 0) 0 = [(S6.mk 10 2 0 0 1 0, 10, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_592 : contrib (h2Exp 0) (S6.mk 14 8 1 4 0 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_593 : contrib (h2Exp 0) (S6.mk 14 9 0 2 3 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_594 : contrib (h2Exp 0) (S6.mk 14 10 1 0 2 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_595 : contrib (h2Exp 0) (S6.mk 14 13 0 0 1 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_596 : contrib (h2Exp 0) (S6.mk 15 0 0 3 0 10) 0 = [] := by rfl
lemma contrib_h2Exp0_0_597 : contrib (h2Exp 0) (S6.mk 15 0 0 3 6 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_598 : contrib (h2Exp 0) (S6.mk 15 0 2 3 2 6) 0 = [] := by rfl
lemma contrib_h2Exp0_0_599 : contrib (h2Exp 0) (S6.mk 15 0 2 3 8 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_600 : contrib (h2Exp 0) (S6.mk 15 0 2 9 2 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_601 : contrib (h2Exp 0) (S6.mk 15 0 4 3 4 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_602 : contrib (h2Exp 0) (S6.mk 15 0 6 3 0 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_603 : contrib (h2Exp 0) (S6.mk 15 0 8 3 2 0) 0 = [(S6.mk 8 0 2 2 1 0, 8, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_604 : contrib (h2Exp 0) (S6.mk 15 1 1 1 5 5) 0 = [] := by rfl
lemma contrib_h2Exp0_0_605 : contrib (h2Exp 0) (S6.mk 15 1 3 1 1 7) 0 = [] := by rfl
lemma contrib_h2Exp0_0_606 : contrib (h2Exp 0) (S6.mk 15 1 3 1 7 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_607 : contrib (h2Exp 0) (S6.mk 15 1 3 7 1 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_608 : contrib (h2Exp 0) (S6.mk 15 1 5 1 3 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_609 : contrib (h2Exp 0) (S6.mk 15 1 9 1 1 1) 0 = [(S6.mk 8 1 3 0 0 1, 8, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_610 : contrib (h2Exp 0) (S6.mk 15 2 0 5 2 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_611 : contrib (h2Exp 0) (S6.mk 15 2 2 5 4 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_612 : contrib (h2Exp 0) (S6.mk 15 2 4 5 0 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_613 : contrib (h2Exp 0) (S6.mk 15 3 1 3 1 5) 0 = [] := by rfl
lemma contrib_h2Exp0_0_614 : contrib (h2Exp 0) (S6.mk 15 3 3 3 3 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_615 : contrib (h2Exp 0) (S6.mk 15 4 0 1 4 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_616 : contrib (h2Exp 0) (S6.mk 15 4 2 1 0 6) 0 = [] := by rfl
lemma contrib_h2Exp0_0_617 : contrib (h2Exp 0) (S6.mk 15 4 2 1 6 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_618 : contrib (h2Exp 0) (S6.mk 15 4 2 7 0 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_619 : contrib (h2Exp 0) (S6.mk 15 4 4 1 2 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_620 : contrib (h2Exp 0) (S6.mk 15 4 8 1 0 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_621 : contrib (h2Exp 0) (S6.mk 15 6 0 3 0 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_622 : contrib (h2Exp 0) (S6.mk 15 6 2 3 2 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_623 : contrib (h2Exp 0) (S6.mk 15 7 3 1 1 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_624 : contrib (h2Exp 0) (S6.mk 15 10 2 1 0 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_625 : contrib (h2Exp 0) (S6.mk 16 0 1 4 4 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_626 : contrib (h2Exp 0) (S6.mk 16 0 3 4 0 5) 0 = [] := by rfl
lemma contrib_h2Exp0_0_627 : contrib (h2Exp 0) (S6.mk 16 0 5 4 2 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_628 : contrib (h2Exp 0) (S6.mk 16 1 0 2 1 8) 0 = [] := by rfl
lemma contrib_h2Exp0_0_629 : contrib (h2Exp 0) (S6.mk 16 1 0 2 7 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_630 : contrib (h2Exp 0) (S6.mk 16 1 0 8 1 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_631 : contrib (h2Exp 0) (S6.mk 16 1 2 2 3 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_632 : contrib (h2Exp 0) (S6.mk 16 1 4 2 5 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_633 : contrib (h2Exp 0) (S6.mk 16 1 6 2 1 2) 0 = [(S6.mk 9 1 0 1 0 2, 9, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_634 : contrib (h2Exp 0) (S6.mk 16 2 1 0 0 9) 0 = [] := by rfl
lemma contrib_h2Exp0_0_635 : contrib (h2Exp 0) (S6.mk 16 2 1 0 6 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_636 : contrib (h2Exp 0) (S6.mk 16 2 1 6 0 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_637 : contrib (h2Exp 0) (S6.mk 16 2 3 0 2 5) 0 = [] := by rfl
lemma contrib_h2Exp0_0_638 : contrib (h2Exp 0) (S6.mk 16 2 5 0 4 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_639 : contrib (h2Exp 0) (S6.mk 16 2 7 0 0 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_640 : contrib (h2Exp 0) (S6.mk 16 3 0 4 3 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_641 : contrib (h2Exp 0) (S6.mk 16 3 4 4 1 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_642 : contrib (h2Exp 0) (S6.mk 16 4 1 2 2 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_643 : contrib (h2Exp 0) (S6.mk 16 4 5 2 0 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_644 : contrib (h2Exp 0) (S6.mk 16 5 0 0 5 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_645 : contrib (h2Exp 0) (S6.mk 16 5 2 0 1 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_646 : contrib (h2Exp 0) (S6.mk 16 5 4 0 3 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_647 : contrib (h2Exp 0) (S6.mk 16 7 0 2 1 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_648 : contrib (h2Exp 0) (S6.mk 16 8 1 0 0 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_649 : contrib (h2Exp 0) (S6.mk 17 0 0 5 0 6) 0 = [] := by rfl
lemma contrib_h2Exp0_0_650 : contrib (h2Exp 0) (S6.mk 17 0 0 5 6 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_651 : contrib (h2Exp 0) (S6.mk 17 0 0 11 0 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_652 : contrib (h2Exp 0) (S6.mk 17 0 2 5 2 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_653 : contrib (h2Exp 0) (S6.mk 17 0 6 5 0 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_654 : contrib (h2Exp 0) (S6.mk 17 1 1 3 5 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_655 : contrib (h2Exp 0) (S6.mk 17 1 3 3 1 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_656 : contrib (h2Exp 0) (S6.mk 17 2 0 1 2 6) 0 = [] := by rfl
lemma contrib_h2Exp0_0_657 : contrib (h2Exp 0) (S6.mk 17 2 0 1 8 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_658 : contrib (h2Exp 0) (S6.mk 17 2 0 7 2 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_659 : contrib (h2Exp 0) (S6.mk 17 2 2 1 4 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_660 : contrib (h2Exp 0) (S6.mk 17 2 4 1 0 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_661 : contrib (h2Exp 0) (S6.mk 17 2 6 1 2 0) 0 = [(S6.mk 10 2 0 0 1 0, 10, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp0_0_662 : contrib (h2Exp 0) (S6.mk 17 3 1 5 1 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_663 : contrib (h2Exp 0) (S6.mk 17 4 0 3 4 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_664 : contrib (h2Exp 0) (S6.mk 17 4 2 3 0 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_665 : contrib (h2Exp 0) (S6.mk 17 5 1 1 3 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_666 : contrib (h2Exp 0) (S6.mk 17 6 0 5 0 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_667 : contrib (h2Exp 0) (S6.mk 17 8 0 1 2 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_668 : contrib (h2Exp 0) (S6.mk 18 0 1 0 4 5) 0 = [] := by rfl
lemma contrib_h2Exp0_0_669 : contrib (h2Exp 0) (S6.mk 18 0 3 0 0 7) 0 = [] := by rfl
lemma contrib_h2Exp0_0_670 : contrib (h2Exp 0) (S6.mk 18 0 3 0 6 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_671 : contrib (h2Exp 0) (S6.mk 18 0 3 6 0 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_672 : contrib (h2Exp 0) (S6.mk 18 0 5 0 2 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_673 : contrib (h2Exp 0) (S6.mk 18 0 9 0 0 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_674 : contrib (h2Exp 0) (S6.mk 18 1 0 4 1 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_675 : contrib (h2Exp 0) (S6.mk 18 1 2 4 3 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_676 : contrib (h2Exp 0) (S6.mk 18 2 1 2 0 5) 0 = [] := by rfl
lemma contrib_h2Exp0_0_677 : contrib (h2Exp 0) (S6.mk 18 2 3 2 2 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_678 : contrib (h2Exp 0) (S6.mk 18 3 0 0 3 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_679 : contrib (h2Exp 0) (S6.mk 18 3 2 0 5 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_680 : contrib (h2Exp 0) (S6.mk 18 3 4 0 1 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_681 : contrib (h2Exp 0) (S6.mk 18 5 2 2 1 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_682 : contrib (h2Exp 0) (S6.mk 18 6 3 0 0 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_683 : contrib (h2Exp 0) (S6.mk 19 0 0 1 0 8) 0 = [] := by rfl
lemma contrib_h2Exp0_0_684 : contrib (h2Exp 0) (S6.mk 19 0 0 1 6 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_685 : contrib (h2Exp 0) (S6.mk 19 0 0 7 0 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_686 : contrib (h2Exp 0) (S6.mk 19 0 2 1 2 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_687 : contrib (h2Exp 0) (S6.mk 19 0 4 1 4 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_688 : contrib (h2Exp 0) (S6.mk 19 0 6 1 0 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_689 : contrib (h2Exp 0) (S6.mk 19 2 0 3 2 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_690 : contrib (h2Exp 0) (S6.mk 19 2 4 3 0 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_691 : contrib (h2Exp 0) (S6.mk 19 3 1 1 1 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_692 : contrib (h2Exp 0) (S6.mk 19 6 0 1 0 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_693 : contrib (h2Exp 0) (S6.mk 20 0 1 2 4 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_694 : contrib (h2Exp 0) (S6.mk 20 0 3 2 0 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_695 : contrib (h2Exp 0) (S6.mk 20 1 0 0 1 6) 0 = [] := by rfl
lemma contrib_h2Exp0_0_696 : contrib (h2Exp 0) (S6.mk 20 1 0 0 7 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_697 : contrib (h2Exp 0) (S6.mk 20 1 0 6 1 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_698 : contrib (h2Exp 0) (S6.mk 20 1 2 0 3 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_699 : contrib (h2Exp 0) (S6.mk 20 1 6 0 1 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_700 : contrib (h2Exp 0) (S6.mk 20 2 1 4 0 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_701 : contrib (h2Exp 0) (S6.mk 20 3 0 2 3 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_702 : contrib (h2Exp 0) (S6.mk 20 4 1 0 2 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_703 : contrib (h2Exp 0) (S6.mk 20 7 0 0 1 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_704 : contrib (h2Exp 0) (S6.mk 21 0 0 3 0 4) 0 = [] := by rfl
lemma contrib_h2Exp0_0_705 : contrib (h2Exp 0) (S6.mk 21 0 2 3 2 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_706 : contrib (h2Exp 0) (S6.mk 21 1 3 1 1 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_707 : contrib (h2Exp 0) (S6.mk 21 4 2 1 0 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_708 : contrib (h2Exp 0) (S6.mk 22 1 0 2 1 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_709 : contrib (h2Exp 0) (S6.mk 22 2 1 0 0 3) 0 = [] := by rfl
lemma contrib_h2Exp0_0_710 : contrib (h2Exp 0) (S6.mk 23 0 0 5 0 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_711 : contrib (h2Exp 0) (S6.mk 23 2 0 1 2 0) 0 = [] := by rfl
lemma contrib_h2Exp0_0_712 : contrib (h2Exp 0) (S6.mk 24 0 3 0 0 1) 0 = [] := by rfl
lemma contrib_h2Exp0_0_713 : contrib (h2Exp 0) (S6.mk 25 0 0 1 0 2) 0 = [] := by rfl
lemma contrib_h2Exp0_0_714 : contrib (h2Exp 0) (S6.mk 26 1 0 0 1 0) 0 = [] := by rfl

lemma contrib_h2Exp4_0_0 : contrib (h2Exp 4) (S6.mk 0 0 9 6 0 13) 0 = [(S6.mk 1 0 0 5 0 7, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_1 : contrib (h2Exp 4) (S6.mk 0 0 9 6 6 7) 0 = [(S6.mk 1 0 0 5 6 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_2 : contrib (h2Exp 4) (S6.mk 0 0 9 6 12 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_3 : contrib (h2Exp 4) (S6.mk 0 0 9 12 0 7) 0 = [(S6.mk 1 0 0 11 0 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_4 : contrib (h2Exp 4) (S6.mk 0 0 9 12 6 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_5 : contrib (h2Exp 4) (S6.mk 0 0 9 18 0 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_6 : contrib (h2Exp 4) (S6.mk 0 0 11 6 8 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_7 : contrib (h2Exp 4) (S6.mk 0 0 11 12 2 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_8 : contrib (h2Exp 4) (S6.mk 0 0 15 6 0 7) 0 = [(S6.mk 1 0 6 5 0 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_9 : contrib (h2Exp 4) (S6.mk 0 0 15 6 6 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_10 : contrib (h2Exp 4) (S6.mk 0 0 17 6 2 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_11 : contrib (h2Exp 4) (S6.mk 0 0 21 6 0 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_12 : contrib (h2Exp 4) (S6.mk 0 1 12 4 1 10) 0 = [(S6.mk 1 1 3 3 1 4, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_13 : contrib (h2Exp 4) (S6.mk 0 1 14 4 3 6) 0 = [(S6.mk 1 1 5 3 3 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_14 : contrib (h2Exp 4) (S6.mk 0 1 16 4 5 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_15 : contrib (h2Exp 4) (S6.mk 0 1 18 4 1 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_16 : contrib (h2Exp 4) (S6.mk 0 2 11 2 4 9) 0 = [(S6.mk 1 2 2 1 4 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_17 : contrib (h2Exp 4) (S6.mk 0 2 11 2 10 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_18 : contrib (h2Exp 4) (S6.mk 0 2 11 8 4 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_19 : contrib (h2Exp 4) (S6.mk 0 2 13 2 0 11) 0 = [(S6.mk 1 2 4 1 0 5, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_20 : contrib (h2Exp 4) (S6.mk 0 2 15 2 2 7) 0 = [(S6.mk 1 2 6 1 2 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_21 : contrib (h2Exp 4) (S6.mk 0 2 17 2 4 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_22 : contrib (h2Exp 4) (S6.mk 0 2 19 2 0 5) 0 = [] := by rfl
lemma contrib_h2Exp4_0_23 : contrib (h2Exp 4) (S6.mk 0 3 10 6 1 8) 0 = [(S6.mk 1 0 0 5 0 7, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 1 3 1 5 1 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_24 : contrib (h2Exp 4) (S6.mk 0 3 10 12 1 2) 0 = [(S6.mk 1 0 0 11 0 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_25 : contrib (h2Exp 4) (S6.mk 0 3 12 6 3 4) 0 = [(S6.mk 1 0 2 5 2 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_26 : contrib (h2Exp 4) (S6.mk 0 3 16 6 1 2) 0 = [(S6.mk 1 0 6 5 0 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_27 : contrib (h2Exp 4) (S6.mk 0 4 11 4 6 3) 0 = [(S6.mk 1 1 1 3 5 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_28 : contrib (h2Exp 4) (S6.mk 0 4 13 4 2 5) 0 = [(S6.mk 1 1 3 3 1 4, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_29 : contrib (h2Exp 4) (S6.mk 0 4 17 4 0 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_30 : contrib (h2Exp 4) (S6.mk 0 5 10 2 3 8) 0 = [(S6.mk 1 2 0 1 2 7, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 1 5 1 1 3 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_31 : contrib (h2Exp 4) (S6.mk 0 5 12 2 5 4) 0 = [(S6.mk 1 2 2 1 4 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_32 : contrib (h2Exp 4) (S6.mk 0 5 14 2 1 6) 0 = [(S6.mk 1 2 4 1 0 5, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 1 5 5 1 1 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_33 : contrib (h2Exp 4) (S6.mk 0 5 16 2 3 2) 0 = [(S6.mk 1 2 6 1 2 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_34 : contrib (h2Exp 4) (S6.mk 0 6 9 6 0 7) 0 = [(S6.mk 1 6 0 5 0 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_35 : contrib (h2Exp 4) (S6.mk 0 6 9 6 6 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_36 : contrib (h2Exp 4) (S6.mk 0 6 9 12 0 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_37 : contrib (h2Exp 4) (S6.mk 0 6 11 6 2 3) 0 = [(S6.mk 1 3 1 5 1 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_38 : contrib (h2Exp 4) (S6.mk 0 7 10 4 5 2) 0 = [(S6.mk 1 4 0 3 4 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_39 : contrib (h2Exp 4) (S6.mk 0 7 12 4 1 4) 0 = [(S6.mk 1 4 2 3 0 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_40 : contrib (h2Exp 4) (S6.mk 0 8 11 2 4 3) 0 = [(S6.mk 1 5 1 1 3 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_41 : contrib (h2Exp 4) (S6.mk 0 8 13 2 0 5) 0 = [] := by rfl
lemma contrib_h2Exp4_0_42 : contrib (h2Exp 4) (S6.mk 0 12 9 6 0 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_43 : contrib (h2Exp 4) (S6.mk 1 0 12 7 0 8) 0 = [(S6.mk 1 0 0 5 0 7, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 2 0 3 6 0 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_44 : contrib (h2Exp 4) (S6.mk 1 0 12 7 6 2) 0 = [(S6.mk 1 0 0 5 6 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_45 : contrib (h2Exp 4) (S6.mk 1 0 14 7 2 4) 0 = [(S6.mk 1 0 2 5 2 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_46 : contrib (h2Exp 4) (S6.mk 1 0 18 7 0 2) 0 = [(S6.mk 1 0 6 5 0 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_47 : contrib (h2Exp 4) (S6.mk 1 1 13 5 5 3) 0 = [(S6.mk 1 1 1 3 5 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_48 : contrib (h2Exp 4) (S6.mk 1 1 15 5 1 5) 0 = [(S6.mk 1 1 3 3 1 4, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_49 : contrib (h2Exp 4) (S6.mk 1 2 12 3 2 8) 0 = [(S6.mk 1 2 0 1 2 7, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 2 2 3 2 2 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_50 : contrib (h2Exp 4) (S6.mk 1 2 12 9 2 2) 0 = [(S6.mk 1 2 0 7 2 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_51 : contrib (h2Exp 4) (S6.mk 1 2 14 3 4 4) 0 = [(S6.mk 1 2 2 1 4 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_52 : contrib (h2Exp 4) (S6.mk 1 2 18 3 2 2) 0 = [(S6.mk 1 2 6 1 2 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_53 : contrib (h2Exp 4) (S6.mk 1 3 7 1 7 9) 0 = [] := by rfl
lemma contrib_h2Exp4_0_54 : contrib (h2Exp 4) (S6.mk 1 3 7 1 13 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_55 : contrib (h2Exp 4) (S6.mk 1 3 7 7 7 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_56 : contrib (h2Exp 4) (S6.mk 1 3 9 1 3 11) 0 = [(S6.mk 2 3 0 0 3 5, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_57 : contrib (h2Exp 4) (S6.mk 1 3 9 1 9 5) 0 = [] := by rfl
lemma contrib_h2Exp4_0_58 : contrib (h2Exp 4) (S6.mk 1 3 9 7 3 5) 0 = [] := by rfl
lemma contrib_h2Exp4_0_59 : contrib (h2Exp 4) (S6.mk 1 3 11 1 5 7) 0 = [(S6.mk 2 0 1 0 4 6, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 2 3 2 0 5 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_60 : contrib (h2Exp 4) (S6.mk 1 3 11 1 11 1) 0 = [(S6.mk 2 0 1 0 10 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_61 : contrib (h2Exp 4) (S6.mk 1 3 11 7 5 1) 0 = [(S6.mk 2 0 1 6 4 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_62 : contrib (h2Exp 4) (S6.mk 1 3 13 1 1 9) 0 = [(S6.mk 2 0 3 0 0 8, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 2 3 4 0 1 3, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_63 : contrib (h2Exp 4) (S6.mk 1 3 13 1 7 3) 0 = [(S6.mk 2 0 3 0 6 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_64 : contrib (h2Exp 4) (S6.mk 1 3 13 7 1 3) 0 = [(S6.mk 1 3 1 5 1 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 2 0 3 6 0 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_65 : contrib (h2Exp 4) (S6.mk 1 3 15 1 3 5) 0 = [(S6.mk 2 0 5 0 2 4, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_66 : contrib (h2Exp 4) (S6.mk 1 3 17 1 5 1) 0 = [(S6.mk 2 0 7 0 4 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_67 : contrib (h2Exp 4) (S6.mk 1 4 8 5 6 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_68 : contrib (h2Exp 4) (S6.mk 1 4 10 5 2 6) 0 = [(S6.mk 2 1 0 4 1 5, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 2 4 1 4 2 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_69 : contrib (h2Exp 4) (S6.mk 1 4 12 5 4 2) 0 = [(S6.mk 1 4 0 3 4 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 2 1 2 4 3 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_70 : contrib (h2Exp 4) (S6.mk 1 5 7 3 3 9) 0 = [] := by rfl
lemma contrib_h2Exp4_0_71 : contrib (h2Exp 4) (S6.mk 1 5 7 3 9 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_72 : contrib (h2Exp 4) (S6.mk 1 5 7 9 3 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_73 : contrib (h2Exp 4) (S6.mk 1 5 9 3 5 5) 0 = [] := by rfl
lemma contrib_h2Exp4_0_74 : contrib (h2Exp 4) (S6.mk 1 5 11 3 1 7) 0 = [(S6.mk 2 2 1 2 0 6, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 2 5 2 2 1 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_75 : contrib (h2Exp 4) (S6.mk 1 5 11 3 7 1) 0 = [(S6.mk 2 2 1 2 6 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_76 : contrib (h2Exp 4) (S6.mk 1 5 11 9 1 1) 0 = [(S6.mk 2 2 1 8 0 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_77 : contrib (h2Exp 4) (S6.mk 1 5 13 3 3 3) 0 = [(S6.mk 1 5 1 1 3 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 2 2 3 2 2 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_78 : contrib (h2Exp 4) (S6.mk 1 5 17 3 1 1) 0 = [(S6.mk 1 5 5 1 1 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 2 2 7 2 0 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_79 : contrib (h2Exp 4) (S6.mk 1 6 6 1 6 8) 0 = [] := by rfl
lemma contrib_h2Exp4_0_80 : contrib (h2Exp 4) (S6.mk 1 6 6 1 12 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_81 : contrib (h2Exp 4) (S6.mk 1 6 6 7 6 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_82 : contrib (h2Exp 4) (S6.mk 1 6 8 1 2 10) 0 = [] := by rfl
lemma contrib_h2Exp4_0_83 : contrib (h2Exp 4) (S6.mk 1 6 8 1 8 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_84 : contrib (h2Exp 4) (S6.mk 1 6 8 7 2 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_85 : contrib (h2Exp 4) (S6.mk 1 6 10 1 4 6) 0 = [(S6.mk 2 3 0 0 3 5, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 2 6 1 0 4 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_86 : contrib (h2Exp 4) (S6.mk 1 6 10 1 10 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_87 : contrib (h2Exp 4) (S6.mk 1 6 10 7 4 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_88 : contrib (h2Exp 4) (S6.mk 1 6 12 1 6 2) 0 = [(S6.mk 2 3 2 0 5 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_89 : contrib (h2Exp 4) (S6.mk 1 6 14 1 2 4) 0 = [(S6.mk 2 3 4 0 1 3, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_90 : contrib (h2Exp 4) (S6.mk 1 7 7 5 5 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_91 : contrib (h2Exp 4) (S6.mk 1 7 9 5 1 5) 0 = [] := by rfl
lemma contrib_h2Exp4_0_92 : contrib (h2Exp 4) (S6.mk 1 7 11 5 3 1) 0 = [(S6.mk 2 4 1 4 2 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_93 : contrib (h2Exp 4) (S6.mk 1 8 6 3 2 8) 0 = [] := by rfl
lemma contrib_h2Exp4_0_94 : contrib (h2Exp 4) (S6.mk 1 8 6 3 8 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_95 : contrib (h2Exp 4) (S6.mk 1 8 6 9 2 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_96 : contrib (h2Exp 4) (S6.mk 1 8 8 3 4 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_97 : contrib (h2Exp 4) (S6.mk 1 8 10 3 6 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_98 : contrib (h2Exp 4) (S6.mk 1 8 12 3 2 2) 0 = [(S6.mk 1 8 0 1 2 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 2 5 2 2 1 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_99 : contrib (h2Exp 4) (S6.mk 1 9 7 1 1 9) 0 = [] := by rfl
lemma contrib_h2Exp4_0_100 : contrib (h2Exp 4) (S6.mk 1 9 9 1 3 5) 0 = [] := by rfl
lemma contrib_h2Exp4_0_101 : contrib (h2Exp 4) (S6.mk 1 9 11 1 5 1) 0 = [(S6.mk 2 6 1 0 4 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_102 : contrib (h2Exp 4) (S6.mk 1 9 13 1 1 3) 0 = [(S6.mk 2 6 3 0 0 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_103 : contrib (h2Exp 4) (S6.mk 1 10 6 5 4 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_104 : contrib (h2Exp 4) (S6.mk 1 10 10 5 2 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_105 : contrib (h2Exp 4) (S6.mk 1 11 7 3 3 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_106 : contrib (h2Exp 4) (S6.mk 1 11 11 3 1 1) 0 = [(S6.mk 2 8 1 2 0 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_107 : contrib (h2Exp 4) (S6.mk 1 12 8 1 2 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_108 : contrib (h2Exp 4) (S6.mk 1 14 6 3 2 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_109 : contrib (h2Exp 4) (S6.mk 2 0 9 2 6 9) 0 = [(S6.mk 3 0 0 1 6 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_110 : contrib (h2Exp 4) (S6.mk 2 0 9 8 6 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_111 : contrib (h2Exp 4) (S6.mk 2 0 11 2 2 11) 0 = [(S6.mk 3 0 2 1 2 5, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_112 : contrib (h2Exp 4) (S6.mk 2 0 11 8 2 5) 0 = [] := by rfl
lemma contrib_h2Exp4_0_113 : contrib (h2Exp 4) (S6.mk 2 0 13 2 4 7) 0 = [(S6.mk 2 0 1 0 4 6, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 0 4 1 4 1, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_114 : contrib (h2Exp 4) (S6.mk 2 0 13 2 10 1) 0 = [(S6.mk 2 0 1 0 10 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_115 : contrib (h2Exp 4) (S6.mk 2 0 15 2 6 3) 0 = [(S6.mk 2 0 3 0 6 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_116 : contrib (h2Exp 4) (S6.mk 2 0 17 2 2 5) 0 = [(S6.mk 2 0 5 0 2 4, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_117 : contrib (h2Exp 4) (S6.mk 2 1 12 6 1 6) 0 = [(S6.mk 1 0 6 5 0 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 2 1 0 4 1 5, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 1 3 5 1 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_118 : contrib (h2Exp 4) (S6.mk 2 1 14 6 3 2) 0 = [(S6.mk 2 1 2 4 3 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_119 : contrib (h2Exp 4) (S6.mk 2 2 9 4 2 9) 0 = [(S6.mk 1 1 3 3 1 4, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 3 2 0 3 2 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_120 : contrib (h2Exp 4) (S6.mk 2 2 9 4 8 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_121 : contrib (h2Exp 4) (S6.mk 2 2 9 10 2 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_122 : contrib (h2Exp 4) (S6.mk 2 2 11 4 4 5) 0 = [(S6.mk 1 1 5 3 3 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_123 : contrib (h2Exp 4) (S6.mk 2 2 13 4 6 1) 0 = [(S6.mk 2 2 1 2 6 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_124 : contrib (h2Exp 4) (S6.mk 2 2 15 4 2 3) 0 = [(S6.mk 2 2 3 2 2 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_125 : contrib (h2Exp 4) (S6.mk 2 3 8 2 5 8) 0 = [(S6.mk 1 2 2 1 4 3, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_126 : contrib (h2Exp 4) (S6.mk 2 3 8 2 11 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_127 : contrib (h2Exp 4) (S6.mk 2 3 8 8 5 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_128 : contrib (h2Exp 4) (S6.mk 2 3 10 2 1 10) 0 = [(S6.mk 1 2 4 1 0 5, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 3 0 0 1 0 9, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 3 1 1 1 4, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_129 : contrib (h2Exp 4) (S6.mk 2 3 10 2 7 4) 0 = [(S6.mk 3 0 0 1 6 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_130 : contrib (h2Exp 4) (S6.mk 2 3 12 2 3 6) 0 = [(S6.mk 1 2 6 1 2 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 2 3 0 0 3 5, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 0 2 1 2 5, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 3 3 1 3 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_131 : contrib (h2Exp 4) (S6.mk 2 3 14 2 5 2) 0 = [(S6.mk 2 3 2 0 5 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 0 4 1 4 1, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_132 : contrib (h2Exp 4) (S6.mk 2 3 16 2 1 4) 0 = [(S6.mk 2 3 4 0 1 3, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 0 6 1 0 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_133 : contrib (h2Exp 4) (S6.mk 2 4 7 6 2 7) 0 = [(S6.mk 1 0 0 5 0 7, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 1 3 1 5 1 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_134 : contrib (h2Exp 4) (S6.mk 2 4 7 6 8 1) 0 = [(S6.mk 1 0 0 5 6 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_135 : contrib (h2Exp 4) (S6.mk 2 4 9 6 4 3) 0 = [(S6.mk 1 0 2 5 2 3, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_136 : contrib (h2Exp 4) (S6.mk 2 4 13 6 2 1) 0 = [(S6.mk 1 0 6 5 0 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 2 4 1 4 2 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 1 3 5 1 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_137 : contrib (h2Exp 4) (S6.mk 2 5 8 4 7 2) 0 = [(S6.mk 1 1 1 3 5 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_138 : contrib (h2Exp 4) (S6.mk 2 5 14 4 1 2) 0 = [(S6.mk 2 5 2 2 1 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 2 4 3 0 1, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_139 : contrib (h2Exp 4) (S6.mk 2 6 7 2 10 1) 0 = [(S6.mk 1 2 0 1 8 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_140 : contrib (h2Exp 4) (S6.mk 2 6 7 8 4 1) 0 = [(S6.mk 1 2 0 7 2 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_141 : contrib (h2Exp 4) (S6.mk 2 6 9 2 6 3) 0 = [(S6.mk 1 2 2 1 4 3, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_142 : contrib (h2Exp 4) (S6.mk 2 6 11 2 2 5) 0 = [(S6.mk 1 2 4 1 0 5, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 1 5 5 1 1 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 3 3 1 1 1 4, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_143 : contrib (h2Exp 4) (S6.mk 2 6 13 2 4 1) 0 = [(S6.mk 1 2 6 1 2 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 2 6 1 0 4 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 3 3 1 3 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_144 : contrib (h2Exp 4) (S6.mk 2 7 6 6 1 6) 0 = [(S6.mk 1 6 0 5 0 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_145 : contrib (h2Exp 4) (S6.mk 2 7 6 6 7 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_146 : contrib (h2Exp 4) (S6.mk 2 7 6 12 1 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_147 : contrib (h2Exp 4) (S6.mk 2 7 8 6 3 2) 0 = [(S6.mk 1 3 1 5 1 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_148 : contrib (h2Exp 4) (S6.mk 2 9 6 2 3 6) 0 = [(S6.mk 1 8 0 1 2 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_149 : contrib (h2Exp 4) (S6.mk 2 9 6 2 9 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_150 : contrib (h2Exp 4) (S6.mk 2 9 6 8 3 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_151 : contrib (h2Exp 4) (S6.mk 2 9 8 2 5 2) 0 = [(S6.mk 1 5 1 1 3 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_152 : contrib (h2Exp 4) (S6.mk 2 9 12 2 3 0) 0 = [(S6.mk 1 5 5 1 1 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_153 : contrib (h2Exp 4) (S6.mk 2 10 7 6 2 1) 0 = [(S6.mk 1 6 0 5 0 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_154 : contrib (h2Exp 4) (S6.mk 2 11 6 4 5 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_155 : contrib (h2Exp 4) (S6.mk 2 11 8 4 1 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_156 : contrib (h2Exp 4) (S6.mk 2 12 7 2 4 1) 0 = [(S6.mk 1 8 0 1 2 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_157 : contrib (h2Exp 4) (S6.mk 2 15 6 2 3 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_158 : contrib (h2Exp 4) (S6.mk 3 0 12 3 6 4) 0 = [(S6.mk 3 0 0 1 6 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_159 : contrib (h2Exp 4) (S6.mk 3 1 9 1 1 13) 0 = [(S6.mk 2 0 3 0 0 8, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 1 0 0 1 7, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_160 : contrib (h2Exp 4) (S6.mk 3 1 9 1 7 7) 0 = [(S6.mk 2 0 3 0 6 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 1 0 0 7 1, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_161 : contrib (h2Exp 4) (S6.mk 3 1 9 1 13 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_162 : contrib (h2Exp 4) (S6.mk 3 1 9 7 1 7) 0 = [(S6.mk 1 0 0 5 0 7, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 2 0 3 6 0 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 1 0 6 1 1, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_163 : contrib (h2Exp 4) (S6.mk 3 1 9 7 7 1) 0 = [(S6.mk 1 0 0 5 6 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_164 : contrib (h2Exp 4) (S6.mk 3 1 9 13 1 1) 0 = [(S6.mk 1 0 0 11 0 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_165 : contrib (h2Exp 4) (S6.mk 3 1 15 1 7 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_166 : contrib (h2Exp 4) (S6.mk 3 3 11 3 5 3) 0 = [(S6.mk 1 2 2 1 4 3, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 0 1 2 4 2, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_167 : contrib (h2Exp 4) (S6.mk 3 3 15 3 3 1) 0 = [(S6.mk 1 2 6 1 2 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 3 3 1 3 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 0 5 2 2 0, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_168 : contrib (h2Exp 4) (S6.mk 4 0 9 4 6 5) 0 = [] := by rfl
lemma contrib_h2Exp4_0_169 : contrib (h2Exp 4) (S6.mk 4 0 11 4 2 7) 0 = [(S6.mk 5 0 2 3 2 1, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_170 : contrib (h2Exp 4) (S6.mk 4 0 11 4 8 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_171 : contrib (h2Exp 4) (S6.mk 4 0 11 10 2 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_172 : contrib (h2Exp 4) (S6.mk 4 0 17 4 2 1) 0 = [(S6.mk 4 0 5 2 2 0, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_173 : contrib (h2Exp 4) (S6.mk 4 1 6 2 7 8) 0 = [(S6.mk 3 0 0 1 6 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_174 : contrib (h2Exp 4) (S6.mk 4 1 6 2 13 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_175 : contrib (h2Exp 4) (S6.mk 4 1 6 8 7 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_176 : contrib (h2Exp 4) (S6.mk 4 1 8 2 3 10) 0 = [(S6.mk 3 0 2 1 2 5, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_177 : contrib (h2Exp 4) (S6.mk 4 1 8 2 9 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_178 : contrib (h2Exp 4) (S6.mk 4 1 8 8 3 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_179 : contrib (h2Exp 4) (S6.mk 4 1 10 2 5 6) 0 = [(S6.mk 2 0 1 0 4 6, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 0 4 1 4 1, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 5 1 1 1 5 0, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_180 : contrib (h2Exp 4) (S6.mk 4 1 10 2 11 0) 0 = [(S6.mk 2 0 1 0 10 0, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_181 : contrib (h2Exp 4) (S6.mk 4 1 10 8 5 0) 0 = [(S6.mk 2 0 1 6 4 0, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_182 : contrib (h2Exp 4) (S6.mk 4 1 12 2 7 2) 0 = [(S6.mk 2 0 3 0 6 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 1 0 0 7 1, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_183 : contrib (h2Exp 4) (S6.mk 4 1 14 2 3 4) 0 = [(S6.mk 2 0 5 0 2 4, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 1 2 0 3 3, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_184 : contrib (h2Exp 4) (S6.mk 4 1 16 2 5 0) 0 = [(S6.mk 2 0 7 0 4 0, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_185 : contrib (h2Exp 4) (S6.mk 4 1 18 2 1 2) 0 = [(S6.mk 2 0 9 0 0 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 1 6 0 1 1, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_186 : contrib (h2Exp 4) (S6.mk 4 2 7 0 6 9) 0 = [] := by rfl
lemma contrib_h2Exp4_0_187 : contrib (h2Exp 4) (S6.mk 4 2 7 0 12 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_188 : contrib (h2Exp 4) (S6.mk 4 2 7 6 6 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_189 : contrib (h2Exp 4) (S6.mk 4 2 9 0 2 11) 0 = [] := by rfl
lemma contrib_h2Exp4_0_190 : contrib (h2Exp 4) (S6.mk 4 2 9 0 8 5) 0 = [] := by rfl
lemma contrib_h2Exp4_0_191 : contrib (h2Exp 4) (S6.mk 4 2 9 6 2 5) 0 = [(S6.mk 2 1 0 4 1 5, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 1 3 5 1 0, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_192 : contrib (h2Exp 4) (S6.mk 4 2 11 0 4 7) 0 = [] := by rfl
lemma contrib_h2Exp4_0_193 : contrib (h2Exp 4) (S6.mk 4 2 11 0 10 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_194 : contrib (h2Exp 4) (S6.mk 4 2 11 6 4 1) 0 = [(S6.mk 2 1 2 4 3 1, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_195 : contrib (h2Exp 4) (S6.mk 4 2 13 0 6 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_196 : contrib (h2Exp 4) (S6.mk 4 2 15 0 2 5) 0 = [] := by rfl
lemma contrib_h2Exp4_0_197 : contrib (h2Exp 4) (S6.mk 4 2 17 0 4 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_198 : contrib (h2Exp 4) (S6.mk 4 3 6 4 3 8) 0 = [(S6.mk 3 2 0 3 2 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_199 : contrib (h2Exp 4) (S6.mk 4 3 6 4 9 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_200 : contrib (h2Exp 4) (S6.mk 4 3 6 10 3 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_201 : contrib (h2Exp 4) (S6.mk 4 3 8 4 5 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_202 : contrib (h2Exp 4) (S6.mk 4 3 10 4 7 0) 0 = [(S6.mk 2 2 1 2 6 0, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_203 : contrib (h2Exp 4) (S6.mk 4 3 12 4 3 2) 0 = [(S6.mk 2 2 3 2 2 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 3 0 2 3 1, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 5 0 2 3 2 1, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_204 : contrib (h2Exp 4) (S6.mk 4 4 7 2 2 9) 0 = [(S6.mk 3 0 0 1 0 9, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 3 1 1 1 4, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_205 : contrib (h2Exp 4) (S6.mk 4 4 7 2 8 3) 0 = [(S6.mk 3 0 0 1 6 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_206 : contrib (h2Exp 4) (S6.mk 4 4 7 8 2 3) 0 = [(S6.mk 3 0 0 7 0 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_207 : contrib (h2Exp 4) (S6.mk 4 4 9 2 4 5) 0 = [(S6.mk 2 3 0 0 3 5, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 0 2 1 2 5, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 3 3 1 3 0, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_208 : contrib (h2Exp 4) (S6.mk 4 4 11 2 6 1) 0 = [(S6.mk 2 3 2 0 5 1, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 0 4 1 4 1, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 5 1 1 1 5 0, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_209 : contrib (h2Exp 4) (S6.mk 4 4 13 2 2 3) 0 = [(S6.mk 2 3 4 0 1 3, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 0 6 1 0 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 4 1 0 2 2, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 5 1 3 1 1 2, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_210 : contrib (h2Exp 4) (S6.mk 4 5 6 0 5 8) 0 = [] := by rfl
lemma contrib_h2Exp4_0_211 : contrib (h2Exp 4) (S6.mk 4 5 6 0 11 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_212 : contrib (h2Exp 4) (S6.mk 4 5 6 6 5 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_213 : contrib (h2Exp 4) (S6.mk 4 5 8 0 1 10) 0 = [] := by rfl
lemma contrib_h2Exp4_0_214 : contrib (h2Exp 4) (S6.mk 4 5 8 0 7 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_215 : contrib (h2Exp 4) (S6.mk 4 5 8 6 1 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_216 : contrib (h2Exp 4) (S6.mk 4 5 10 0 3 6) 0 = [] := by rfl
lemma contrib_h2Exp4_0_217 : contrib (h2Exp 4) (S6.mk 4 5 10 0 9 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_218 : contrib (h2Exp 4) (S6.mk 4 5 10 6 3 0) 0 = [(S6.mk 2 4 1 4 2 0, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 1 3 5 1 0, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_219 : contrib (h2Exp 4) (S6.mk 4 5 12 0 5 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_220 : contrib (h2Exp 4) (S6.mk 4 5 14 0 1 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_221 : contrib (h2Exp 4) (S6.mk 4 5 16 0 3 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_222 : contrib (h2Exp 4) (S6.mk 4 6 7 4 4 3) 0 = [(S6.mk 3 2 0 3 2 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_223 : contrib (h2Exp 4) (S6.mk 4 6 9 4 0 5) 0 = [] := by rfl
lemma contrib_h2Exp4_0_224 : contrib (h2Exp 4) (S6.mk 4 6 11 4 2 1) 0 = [(S6.mk 2 5 2 2 1 1, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 2 4 3 0 1, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 5 3 1 3 1 0, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_225 : contrib (h2Exp 4) (S6.mk 4 7 6 2 1 8) 0 = [(S6.mk 3 6 0 1 0 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_226 : contrib (h2Exp 4) (S6.mk 4 7 6 2 7 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_227 : contrib (h2Exp 4) (S6.mk 4 7 6 8 1 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_228 : contrib (h2Exp 4) (S6.mk 4 7 8 2 3 4) 0 = [(S6.mk 3 3 1 1 1 4, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_229 : contrib (h2Exp 4) (S6.mk 4 7 10 2 5 0) 0 = [(S6.mk 2 6 1 0 4 0, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 3 3 1 3 0, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_230 : contrib (h2Exp 4) (S6.mk 4 7 12 2 1 2) 0 = [(S6.mk 2 6 3 0 0 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 7 0 0 1 1, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 5 4 2 1 0 1, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_231 : contrib (h2Exp 4) (S6.mk 4 8 7 0 6 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_232 : contrib (h2Exp 4) (S6.mk 4 8 7 6 0 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_233 : contrib (h2Exp 4) (S6.mk 4 8 9 0 2 5) 0 = [] := by rfl
lemma contrib_h2Exp4_0_234 : contrib (h2Exp 4) (S6.mk 4 8 11 0 4 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_235 : contrib (h2Exp 4) (S6.mk 4 8 13 0 0 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_236 : contrib (h2Exp 4) (S6.mk 4 9 6 4 3 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_237 : contrib (h2Exp 4) (S6.mk 4 9 10 4 1 0) 0 = [(S6.mk 2 8 1 2 0 0, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_238 : contrib (h2Exp 4) (S6.mk 4 10 7 2 2 3) 0 = [(S6.mk 3 6 0 1 0 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_239 : contrib (h2Exp 4) (S6.mk 4 10 11 2 0 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_240 : contrib (h2Exp 4) (S6.mk 4 11 6 0 5 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_241 : contrib (h2Exp 4) (S6.mk 4 11 8 0 1 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_242 : contrib (h2Exp 4) (S6.mk 4 11 10 0 3 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_243 : contrib (h2Exp 4) (S6.mk 4 13 6 2 1 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_244 : contrib (h2Exp 4) (S6.mk 4 14 7 0 0 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_245 : contrib (h2Exp 4) (S6.mk 5 0 10 5 4 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_246 : contrib (h2Exp 4) (S6.mk 5 0 12 5 0 6) 0 = [(S6.mk 1 0 6 5 0 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 5 0 0 3 0 5, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 6 0 3 4 0 0, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_247 : contrib (h2Exp 4) (S6.mk 5 0 14 5 2 2) 0 = [(S6.mk 5 0 2 3 2 1, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_248 : contrib (h2Exp 4) (S6.mk 5 1 7 3 5 7) 0 = [(S6.mk 1 1 1 3 5 2, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 0 1 2 4 2, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_249 : contrib (h2Exp 4) (S6.mk 5 1 7 3 11 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_250 : contrib (h2Exp 4) (S6.mk 5 1 7 9 5 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_251 : contrib (h2Exp 4) (S6.mk 5 1 9 3 1 9) 0 = [(S6.mk 1 1 3 3 1 4, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 3 0 0 1 0 9, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 0 3 2 0 4, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 6 1 0 2 1 3, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_252 : contrib (h2Exp 4) (S6.mk 5 1 9 3 7 3) 0 = [(S6.mk 3 0 0 1 6 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_253 : contrib (h2Exp 4) (S6.mk 5 1 9 9 1 3) 0 = [(S6.mk 3 0 0 7 0 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_254 : contrib (h2Exp 4) (S6.mk 5 1 11 3 3 5) 0 = [(S6.mk 1 1 5 3 3 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 3 0 2 1 2 5, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 0 5 2 2 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_255 : contrib (h2Exp 4) (S6.mk 5 1 13 3 5 1) 0 = [(S6.mk 3 0 4 1 4 1, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 5 1 1 1 5 0, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_256 : contrib (h2Exp 4) (S6.mk 5 1 15 3 1 3) 0 = [(S6.mk 3 0 6 1 0 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 5 1 3 1 1 2, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_257 : contrib (h2Exp 4) (S6.mk 5 2 6 7 2 6) 0 = [(S6.mk 1 2 0 7 2 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 1 0 6 1 1, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_258 : contrib (h2Exp 4) (S6.mk 5 2 6 13 2 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_259 : contrib (h2Exp 4) (S6.mk 5 2 8 1 4 8) 0 = [(S6.mk 1 2 2 1 4 3, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 1 2 0 3 3, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_260 : contrib (h2Exp 4) (S6.mk 5 2 8 1 10 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_261 : contrib (h2Exp 4) (S6.mk 5 2 8 7 4 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_262 : contrib (h2Exp 4) (S6.mk 5 2 10 1 0 10) 0 = [(S6.mk 1 2 4 1 0 5, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 6 2 1 0 0 4, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_263 : contrib (h2Exp 4) (S6.mk 5 2 10 1 6 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_264 : contrib (h2Exp 4) (S6.mk 5 2 10 7 0 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_265 : contrib (h2Exp 4) (S6.mk 5 2 12 1 2 6) 0 = [(S6.mk 1 2 6 1 2 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 1 6 0 1 1, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 6 2 3 0 2 0, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_266 : contrib (h2Exp 4) (S6.mk 5 2 12 7 2 0) 0 = [(S6.mk 3 1 3 5 1 0, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_267 : contrib (h2Exp 4) (S6.mk 5 2 14 1 4 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_268 : contrib (h2Exp 4) (S6.mk 5 2 16 1 0 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_269 : contrib (h2Exp 4) (S6.mk 5 3 7 5 1 7) 0 = [(S6.mk 1 0 0 5 0 7, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 1 3 1 5 1 2, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 2 1 4 0 2, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_270 : contrib (h2Exp 4) (S6.mk 5 3 7 5 7 1) 0 = [(S6.mk 1 0 0 5 6 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_271 : contrib (h2Exp 4) (S6.mk 5 3 7 11 1 1) 0 = [(S6.mk 1 0 0 11 0 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_272 : contrib (h2Exp 4) (S6.mk 5 3 9 5 3 3) 0 = [(S6.mk 1 0 2 5 2 3, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 2 0 3 2 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_273 : contrib (h2Exp 4) (S6.mk 5 3 13 5 1 1) 0 = [(S6.mk 1 0 6 5 0 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 2 4 3 0 1, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 5 3 1 3 1 0, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 6 0 3 4 0 0, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_274 : contrib (h2Exp 4) (S6.mk 5 4 6 3 4 6) 0 = [(S6.mk 1 4 0 3 4 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 3 0 2 3 1, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_275 : contrib (h2Exp 4) (S6.mk 5 4 6 3 10 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_276 : contrib (h2Exp 4) (S6.mk 5 4 6 9 4 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_277 : contrib (h2Exp 4) (S6.mk 5 4 8 3 6 2) 0 = [(S6.mk 1 1 1 3 5 2, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 0 1 2 4 2, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_278 : contrib (h2Exp 4) (S6.mk 5 4 10 3 2 4) 0 = [(S6.mk 1 1 3 3 1 4, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 3 1 1 1 4, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 0 3 2 0 4, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 6 1 0 2 1 3, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_279 : contrib (h2Exp 4) (S6.mk 5 4 12 3 4 0) 0 = [(S6.mk 1 1 5 3 3 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 3 3 1 3 0, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 0 5 2 2 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_280 : contrib (h2Exp 4) (S6.mk 5 4 14 3 0 2) 0 = [(S6.mk 5 4 2 1 0 1, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_281 : contrib (h2Exp 4) (S6.mk 5 5 7 1 3 7) 0 = [(S6.mk 1 2 0 1 2 7, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 1 5 1 1 3 2, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 1 0 0 1 7, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 4 1 0 2 2, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_282 : contrib (h2Exp 4) (S6.mk 5 5 7 1 9 1) 0 = [(S6.mk 1 2 0 1 8 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 1 0 0 7 1, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_283 : contrib (h2Exp 4) (S6.mk 5 5 7 7 3 1) 0 = [(S6.mk 1 2 0 7 2 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 1 0 6 1 1, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_284 : contrib (h2Exp 4) (S6.mk 5 5 9 1 5 3) 0 = [(S6.mk 1 2 2 1 4 3, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 1 2 0 3 3, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_285 : contrib (h2Exp 4) (S6.mk 5 5 11 1 1 5) 0 = [(S6.mk 1 2 4 1 0 5, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 1 5 5 1 1 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 4 5 0 0 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 6 2 1 0 0 4, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_286 : contrib (h2Exp 4) (S6.mk 5 5 13 1 3 1) 0 = [(S6.mk 1 2 6 1 2 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 1 6 0 1 1, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 6 2 3 0 2 0, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_287 : contrib (h2Exp 4) (S6.mk 5 6 6 5 0 6) 0 = [(S6.mk 1 6 0 5 0 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_288 : contrib (h2Exp 4) (S6.mk 5 6 6 5 6 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_289 : contrib (h2Exp 4) (S6.mk 5 6 8 5 2 2) 0 = [(S6.mk 1 3 1 5 1 2, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 2 1 4 0 2, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_290 : contrib (h2Exp 4) (S6.mk 5 6 12 5 0 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_291 : contrib (h2Exp 4) (S6.mk 5 7 7 3 5 1) 0 = [(S6.mk 1 4 0 3 4 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 3 0 2 3 1, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_292 : contrib (h2Exp 4) (S6.mk 5 7 9 3 1 3) 0 = [(S6.mk 1 4 2 3 0 3, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 6 0 1 0 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_293 : contrib (h2Exp 4) (S6.mk 5 8 6 1 2 6) 0 = [(S6.mk 1 8 0 1 2 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 7 0 0 1 1, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_294 : contrib (h2Exp 4) (S6.mk 5 8 6 1 8 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_295 : contrib (h2Exp 4) (S6.mk 5 8 6 7 2 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_296 : contrib (h2Exp 4) (S6.mk 5 8 8 1 4 2) 0 = [(S6.mk 1 5 1 1 3 2, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 4 1 0 2 2, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_297 : contrib (h2Exp 4) (S6.mk 5 8 12 1 2 0) 0 = [(S6.mk 1 5 5 1 1 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 4 5 0 0 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_298 : contrib (h2Exp 4) (S6.mk 5 9 7 5 1 1) 0 = [(S6.mk 1 6 0 5 0 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_299 : contrib (h2Exp 4) (S6.mk 5 10 6 3 4 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_300 : contrib (h2Exp 4) (S6.mk 5 10 8 3 0 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_301 : contrib (h2Exp 4) (S6.mk 5 11 7 1 3 1) 0 = [(S6.mk 1 8 0 1 2 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 7 0 0 1 1, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_302 : contrib (h2Exp 4) (S6.mk 5 14 6 1 2 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_303 : contrib (h2Exp 4) (S6.mk 6 0 7 0 4 11) 0 = [(S6.mk 2 0 1 0 4 6, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_304 : contrib (h2Exp 4) (S6.mk 6 0 7 0 10 5) 0 = [(S6.mk 2 0 1 0 10 0, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_305 : contrib (h2Exp 4) (S6.mk 6 0 7 6 4 5) 0 = [(S6.mk 2 0 1 6 4 0, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_306 : contrib (h2Exp 4) (S6.mk 6 0 9 0 0 13) 0 = [(S6.mk 2 0 3 0 0 8, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_307 : contrib (h2Exp 4) (S6.mk 6 0 9 0 6 7) 0 = [(S6.mk 2 0 3 0 6 2, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_308 : contrib (h2Exp 4) (S6.mk 6 0 9 0 12 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_309 : contrib (h2Exp 4) (S6.mk 6 0 9 6 0 7) 0 = [(S6.mk 1 0 0 5 0 7, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 2 0 3 6 0 2, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 7 0 0 5 0 1, 7, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_310 : contrib (h2Exp 4) (S6.mk 6 0 9 6 6 1) 0 = [(S6.mk 1 0 0 5 6 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_311 : contrib (h2Exp 4) (S6.mk 6 0 9 12 0 1) 0 = [(S6.mk 1 0 0 11 0 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_312 : contrib (h2Exp 4) (S6.mk 6 0 11 0 2 9) 0 = [(S6.mk 2 0 5 0 2 4, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_313 : contrib (h2Exp 4) (S6.mk 6 0 11 0 8 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_314 : contrib (h2Exp 4) (S6.mk 6 0 11 6 2 3) 0 = [(S6.mk 1 0 2 5 2 3, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_315 : contrib (h2Exp 4) (S6.mk 6 0 13 0 4 5) 0 = [(S6.mk 2 0 7 0 4 0, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_316 : contrib (h2Exp 4) (S6.mk 6 0 15 0 0 7) 0 = [(S6.mk 2 0 9 0 0 2, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_317 : contrib (h2Exp 4) (S6.mk 6 0 15 0 6 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_318 : contrib (h2Exp 4) (S6.mk 6 0 15 6 0 1) 0 = [(S6.mk 1 0 6 5 0 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 6 0 3 4 0 0, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_319 : contrib (h2Exp 4) (S6.mk 6 0 17 0 2 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_320 : contrib (h2Exp 4) (S6.mk 6 0 21 0 0 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_321 : contrib (h2Exp 4) (S6.mk 6 1 6 4 7 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_322 : contrib (h2Exp 4) (S6.mk 6 1 8 4 3 6) 0 = [(S6.mk 2 1 2 4 3 1, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 5 0 2 3 2 1, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_323 : contrib (h2Exp 4) (S6.mk 6 1 8 4 9 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_324 : contrib (h2Exp 4) (S6.mk 6 1 8 10 3 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_325 : contrib (h2Exp 4) (S6.mk 6 1 10 4 5 2) 0 = [(S6.mk 1 1 1 3 5 2, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 0 1 2 4 2, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_326 : contrib (h2Exp 4) (S6.mk 6 1 12 4 1 4) 0 = [(S6.mk 1 1 3 3 1 4, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 0 3 2 0 4, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 6 1 0 2 1 3, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_327 : contrib (h2Exp 4) (S6.mk 6 1 14 4 3 0) 0 = [(S6.mk 1 1 5 3 3 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 0 5 2 2 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_328 : contrib (h2Exp 4) (S6.mk 6 2 9 2 2 7) 0 = [(S6.mk 1 2 0 1 2 7, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 2 2 3 2 2 2, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 1 0 0 1 7, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 5 1 3 1 1 2, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 7 2 0 1 2 1, 7, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_329 : contrib (h2Exp 4) (S6.mk 6 2 9 2 8 1) 0 = [(S6.mk 1 2 0 1 8 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 1 0 0 7 1, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_330 : contrib (h2Exp 4) (S6.mk 6 2 9 8 2 1) 0 = [(S6.mk 1 2 0 7 2 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 1 0 6 1 1, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_331 : contrib (h2Exp 4) (S6.mk 6 2 15 2 2 1) 0 = [(S6.mk 1 2 6 1 2 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 1 6 0 1 1, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 6 2 3 0 2 0, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_332 : contrib (h2Exp 4) (S6.mk 6 3 10 0 1 8) 0 = [(S6.mk 2 0 3 0 0 8, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 2 3 4 0 1 3, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_333 : contrib (h2Exp 4) (S6.mk 6 3 10 6 1 2) 0 = [(S6.mk 1 3 1 5 1 2, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 2 0 3 6 0 2, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 2 1 4 0 2, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 7 0 0 5 0 1, 7, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_334 : contrib (h2Exp 4) (S6.mk 6 3 16 0 1 2) 0 = [(S6.mk 2 0 9 0 0 2, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_335 : contrib (h2Exp 4) (S6.mk 6 4 11 4 0 3) 0 = [(S6.mk 1 4 2 3 0 3, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_336 : contrib (h2Exp 4) (S6.mk 6 5 8 2 1 6) 0 = [(S6.mk 2 2 1 2 0 6, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 2 5 2 2 1 1, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 5 4 2 1 0 1, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_337 : contrib (h2Exp 4) (S6.mk 6 5 8 8 1 0) 0 = [(S6.mk 2 2 1 8 0 0, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_338 : contrib (h2Exp 4) (S6.mk 6 5 14 2 1 0) 0 = [(S6.mk 1 5 5 1 1 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 2 2 7 2 0 0, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 4 5 0 0 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_339 : contrib (h2Exp 4) (S6.mk 6 6 9 0 0 7) 0 = [(S6.mk 2 6 3 0 0 2, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_340 : contrib (h2Exp 4) (S6.mk 6 6 9 6 0 1) 0 = [(S6.mk 1 6 0 5 0 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_341 : contrib (h2Exp 4) (S6.mk 6 8 9 2 2 1) 0 = [(S6.mk 1 8 0 1 2 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 2 5 2 2 1 1, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 7 0 0 1 1, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 5 4 2 1 0 1, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_342 : contrib (h2Exp 4) (S6.mk 7 0 6 1 6 8) 0 = [(S6.mk 3 0 0 1 6 3, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_343 : contrib (h2Exp 4) (S6.mk 7 0 6 1 12 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_344 : contrib (h2Exp 4) (S6.mk 7 0 6 7 6 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_345 : contrib (h2Exp 4) (S6.mk 7 0 8 1 2 10) 0 = [(S6.mk 3 0 2 1 2 5, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_346 : contrib (h2Exp 4) (S6.mk 7 0 8 1 8 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_347 : contrib (h2Exp 4) (S6.mk 7 0 8 7 2 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_348 : contrib (h2Exp 4) (S6.mk 7 0 10 1 4 6) 0 = [(S6.mk 2 0 1 0 4 6, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 0 4 1 4 1, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 8 0 1 0 4 0, 8, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_349 : contrib (h2Exp 4) (S6.mk 7 0 10 1 10 0) 0 = [(S6.mk 2 0 1 0 10 0, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_350 : contrib (h2Exp 4) (S6.mk 7 0 10 7 4 0) 0 = [(S6.mk 2 0 1 6 4 0, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_351 : contrib (h2Exp 4) (S6.mk 7 0 12 1 0 8) 0 = [(S6.mk 2 0 3 0 0 8, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 0 6 1 0 3, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 8 0 3 0 0 2, 8, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_352 : contrib (h2Exp 4) (S6.mk 7 0 12 1 6 2) 0 = [(S6.mk 2 0 3 0 6 2, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_353 : contrib (h2Exp 4) (S6.mk 7 0 12 7 0 2) 0 = [(S6.mk 2 0 3 6 0 2, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 7 0 0 5 0 1, 7, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_354 : contrib (h2Exp 4) (S6.mk 7 0 14 1 2 4) 0 = [(S6.mk 2 0 5 0 2 4, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_355 : contrib (h2Exp 4) (S6.mk 7 0 16 1 4 0) 0 = [(S6.mk 2 0 7 0 4 0, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_356 : contrib (h2Exp 4) (S6.mk 7 1 9 5 1 5) 0 = [(S6.mk 2 1 0 4 1 5, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 1 3 5 1 0, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 5 0 0 3 0 5, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 6 0 3 4 0 0, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_357 : contrib (h2Exp 4) (S6.mk 7 1 11 5 3 1) 0 = [(S6.mk 2 1 2 4 3 1, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 5 0 2 3 2 1, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_358 : contrib (h2Exp 4) (S6.mk 7 2 6 3 2 8) 0 = [(S6.mk 3 2 0 3 2 3, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 6 1 0 2 1 3, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_359 : contrib (h2Exp 4) (S6.mk 7 2 6 3 8 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_360 : contrib (h2Exp 4) (S6.mk 7 2 6 9 2 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_361 : contrib (h2Exp 4) (S6.mk 7 2 8 3 4 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_362 : contrib (h2Exp 4) (S6.mk 7 2 10 3 6 0) 0 = [(S6.mk 2 2 1 2 6 0, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 5 1 1 1 5 0, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_363 : contrib (h2Exp 4) (S6.mk 7 2 12 3 2 2) 0 = [(S6.mk 2 2 3 2 2 2, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 5 1 3 1 1 2, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 7 2 0 1 2 1, 7, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_364 : contrib (h2Exp 4) (S6.mk 7 3 7 1 1 9) 0 = [(S6.mk 3 0 0 1 0 9, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 3 1 1 1 4, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 6 2 1 0 0 4, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_365 : contrib (h2Exp 4) (S6.mk 7 3 9 1 3 5) 0 = [(S6.mk 2 3 0 0 3 5, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 0 2 1 2 5, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 3 3 1 3 0, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 6 2 3 0 2 0, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_366 : contrib (h2Exp 4) (S6.mk 7 3 11 1 5 1) 0 = [(S6.mk 2 3 2 0 5 1, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 0 4 1 4 1, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 8 0 1 0 4 0, 8, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_367 : contrib (h2Exp 4) (S6.mk 7 3 13 1 1 3) 0 = [(S6.mk 2 3 4 0 1 3, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 0 6 1 0 3, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 8 0 3 0 0 2, 8, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_368 : contrib (h2Exp 4) (S6.mk 7 4 6 5 4 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_369 : contrib (h2Exp 4) (S6.mk 7 4 10 5 2 0) 0 = [(S6.mk 2 4 1 4 2 0, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 1 3 5 1 0, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 5 3 1 3 1 0, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 6 0 3 4 0 0, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_370 : contrib (h2Exp 4) (S6.mk 7 5 11 3 1 1) 0 = [(S6.mk 2 5 2 2 1 1, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 2 4 3 0 1, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 5 4 2 1 0 1, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 8 2 1 2 0 0, 8, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_371 : contrib (h2Exp 4) (S6.mk 7 6 6 1 6 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_372 : contrib (h2Exp 4) (S6.mk 7 6 8 1 2 4) 0 = [(S6.mk 3 3 1 1 1 4, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 6 2 1 0 0 4, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_373 : contrib (h2Exp 4) (S6.mk 8 0 7 2 4 7) 0 = [(S6.mk 4 0 1 2 4 2, 4, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_374 : contrib (h2Exp 4) (S6.mk 8 0 7 2 10 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_375 : contrib (h2Exp 4) (S6.mk 8 0 7 8 4 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_376 : contrib (h2Exp 4) (S6.mk 8 1 6 6 1 6) 0 = [(S6.mk 4 1 0 6 1 1, 4, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 7 0 0 5 0 1, 7, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_377 : contrib (h2Exp 4) (S6.mk 8 1 6 6 7 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_378 : contrib (h2Exp 4) (S6.mk 8 1 6 12 1 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_379 : contrib (h2Exp 4) (S6.mk 8 1 8 6 3 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_380 : contrib (h2Exp 4) (S6.mk 8 1 12 6 1 0) 0 = [(S6.mk 3 1 3 5 1 0, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 6 0 3 4 0 0, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_381 : contrib (h2Exp 4) (S6.mk 8 3 6 2 3 6) 0 = [(S6.mk 4 3 0 2 3 1, 4, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 7 2 0 1 2 1, 7, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_382 : contrib (h2Exp 4) (S6.mk 8 3 6 2 9 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_383 : contrib (h2Exp 4) (S6.mk 8 3 6 8 3 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_384 : contrib (h2Exp 4) (S6.mk 8 5 6 4 5 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_385 : contrib (h2Exp 4) (S6.mk 8 5 8 4 1 2) 0 = [(S6.mk 4 2 1 4 0 2, 4, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_386 : contrib (h2Exp 4) (S6.mk 10 0 7 4 4 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_387 : contrib (h2Exp 4) (S6.mk 10 0 9 4 0 5) 0 = [(S6.mk 5 0 0 3 0 5, 5, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 6 0 3 4 0 0, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_388 : contrib (h2Exp 4) (S6.mk 10 0 11 4 2 1) 0 = [(S6.mk 5 0 2 3 2 1, 5, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_389 : contrib (h2Exp 4) (S6.mk 10 1 6 2 1 8) 0 = [(S6.mk 6 1 0 2 1 3, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 9 0 0 1 0 3, 9, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_390 : contrib (h2Exp 4) (S6.mk 10 1 6 2 7 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_391 : contrib (h2Exp 4) (S6.mk 10 1 6 8 1 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_392 : contrib (h2Exp 4) (S6.mk 10 1 8 2 3 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_393 : contrib (h2Exp 4) (S6.mk 10 1 10 2 5 0) 0 = [(S6.mk 5 1 1 1 5 0, 5, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 8 0 1 0 4 0, 8, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_394 : contrib (h2Exp 4) (S6.mk 10 1 12 2 1 2) 0 = [(S6.mk 5 1 3 1 1 2, 5, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 8 0 3 0 0 2, 8, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 10 1 0 0 1 1, 10, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_395 : contrib (h2Exp 4) (S6.mk 10 2 7 0 0 9) 0 = [(S6.mk 6 2 1 0 0 4, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_396 : contrib (h2Exp 4) (S6.mk 10 2 7 0 6 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_397 : contrib (h2Exp 4) (S6.mk 10 2 7 6 0 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_398 : contrib (h2Exp 4) (S6.mk 10 2 9 0 2 5) 0 = [(S6.mk 6 2 3 0 2 0, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_399 : contrib (h2Exp 4) (S6.mk 10 2 11 0 4 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_400 : contrib (h2Exp 4) (S6.mk 10 3 6 4 3 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_401 : contrib (h2Exp 4) (S6.mk 10 3 10 4 1 0) 0 = [(S6.mk 5 3 1 3 1 0, 5, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 6 0 3 4 0 0, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 8 2 1 2 0 0, 8, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_402 : contrib (h2Exp 4) (S6.mk 10 4 7 2 2 3) 0 = [(S6.mk 6 1 0 2 1 3, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 9 0 0 1 0 3, 9, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_403 : contrib (h2Exp 4) (S6.mk 10 4 11 2 0 1) 0 = [(S6.mk 5 4 2 1 0 1, 5, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_404 : contrib (h2Exp 4) (S6.mk 10 5 6 0 5 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_405 : contrib (h2Exp 4) (S6.mk 10 5 8 0 1 4) 0 = [(S6.mk 6 2 1 0 0 4, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_406 : contrib (h2Exp 4) (S6.mk 10 5 10 0 3 0) 0 = [(S6.mk 6 2 3 0 2 0, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_407 : contrib (h2Exp 4) (S6.mk 10 7 6 2 1 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_408 : contrib (h2Exp 4) (S6.mk 10 8 7 0 0 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_409 : contrib (h2Exp 4) (S6.mk 11 0 6 5 0 6) 0 = [(S6.mk 7 0 0 5 0 1, 7, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_410 : contrib (h2Exp 4) (S6.mk 11 0 6 5 6 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_411 : contrib (h2Exp 4) (S6.mk 11 0 6 11 0 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_412 : contrib (h2Exp 4) (S6.mk 11 1 7 3 5 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_413 : contrib (h2Exp 4) (S6.mk 11 1 9 3 1 3) 0 = [(S6.mk 6 1 0 2 1 3, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 9 0 0 1 0 3, 9, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_414 : contrib (h2Exp 4) (S6.mk 11 2 6 1 2 6) 0 = [(S6.mk 7 2 0 1 2 1, 7, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 10 1 0 0 1 1, 10, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_415 : contrib (h2Exp 4) (S6.mk 11 2 6 1 8 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_416 : contrib (h2Exp 4) (S6.mk 11 2 6 7 2 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_417 : contrib (h2Exp 4) (S6.mk 11 2 8 1 4 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_418 : contrib (h2Exp 4) (S6.mk 11 2 10 1 0 4) 0 = [(S6.mk 6 2 1 0 0 4, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_419 : contrib (h2Exp 4) (S6.mk 11 2 12 1 2 0) 0 = [(S6.mk 6 2 3 0 2 0, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_420 : contrib (h2Exp 4) (S6.mk 11 3 7 5 1 1) 0 = [(S6.mk 7 0 0 5 0 1, 7, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_421 : contrib (h2Exp 4) (S6.mk 11 4 8 3 0 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_422 : contrib (h2Exp 4) (S6.mk 11 5 7 1 3 1) 0 = [(S6.mk 7 2 0 1 2 1, 7, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 10 1 0 0 1 1, 10, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_423 : contrib (h2Exp 4) (S6.mk 11 6 6 5 0 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_424 : contrib (h2Exp 4) (S6.mk 11 8 6 1 2 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_425 : contrib (h2Exp 4) (S6.mk 12 0 1 0 4 11) 0 = [] := by rfl
lemma contrib_h2Exp4_0_426 : contrib (h2Exp 4) (S6.mk 12 0 1 0 10 5) 0 = [] := by rfl
lemma contrib_h2Exp4_0_427 : contrib (h2Exp 4) (S6.mk 12 0 1 6 4 5) 0 = [] := by rfl
lemma contrib_h2Exp4_0_428 : contrib (h2Exp 4) (S6.mk 12 0 3 0 0 13) 0 = [] := by rfl
lemma contrib_h2Exp4_0_429 : contrib (h2Exp 4) (S6.mk 12 0 3 0 6 7) 0 = [] := by rfl
lemma contrib_h2Exp4_0_430 : contrib (h2Exp 4) (S6.mk 12 0 3 0 12 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_431 : contrib (h2Exp 4) (S6.mk 12 0 3 6 0 7) 0 = [] := by rfl
lemma contrib_h2Exp4_0_432 : contrib (h2Exp 4) (S6.mk 12 0 3 6 6 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_433 : contrib (h2Exp 4) (S6.mk 12 0 3 12 0 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_434 : contrib (h2Exp 4) (S6.mk 12 0 5 0 2 9) 0 = [] := by rfl
lemma contrib_h2Exp4_0_435 : contrib (h2Exp 4) (S6.mk 12 0 5 0 8 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_436 : contrib (h2Exp 4) (S6.mk 12 0 5 6 2 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_437 : contrib (h2Exp 4) (S6.mk 12 0 7 0 4 5) 0 = [(S6.mk 8 0 1 0 4 0, 8, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_438 : contrib (h2Exp 4) (S6.mk 12 0 9 0 0 7) 0 = [(S6.mk 8 0 3 0 0 2, 8, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_439 : contrib (h2Exp 4) (S6.mk 12 0 9 0 6 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_440 : contrib (h2Exp 4) (S6.mk 12 0 9 6 0 1) 0 = [(S6.mk 7 0 0 5 0 1, 7, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_441 : contrib (h2Exp 4) (S6.mk 12 0 11 0 2 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_442 : contrib (h2Exp 4) (S6.mk 12 0 15 0 0 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_443 : contrib (h2Exp 4) (S6.mk 12 1 0 4 1 10) 0 = [] := by rfl
lemma contrib_h2Exp4_0_444 : contrib (h2Exp 4) (S6.mk 12 1 0 4 7 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_445 : contrib (h2Exp 4) (S6.mk 12 1 2 4 3 6) 0 = [] := by rfl
lemma contrib_h2Exp4_0_446 : contrib (h2Exp 4) (S6.mk 12 1 2 4 9 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_447 : contrib (h2Exp 4) (S6.mk 12 1 2 10 3 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_448 : contrib (h2Exp 4) (S6.mk 12 1 4 4 5 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_449 : contrib (h2Exp 4) (S6.mk 12 1 6 4 1 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_450 : contrib (h2Exp 4) (S6.mk 12 1 8 4 3 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_451 : contrib (h2Exp 4) (S6.mk 12 2 1 2 0 11) 0 = [] := by rfl
lemma contrib_h2Exp4_0_452 : contrib (h2Exp 4) (S6.mk 12 2 3 2 2 7) 0 = [] := by rfl
lemma contrib_h2Exp4_0_453 : contrib (h2Exp 4) (S6.mk 12 2 3 2 8 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_454 : contrib (h2Exp 4) (S6.mk 12 2 3 8 2 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_455 : contrib (h2Exp 4) (S6.mk 12 2 5 2 4 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_456 : contrib (h2Exp 4) (S6.mk 12 2 9 2 2 1) 0 = [(S6.mk 7 2 0 1 2 1, 7, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 10 1 0 0 1 1, 10, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_457 : contrib (h2Exp 4) (S6.mk 12 3 0 0 3 10) 0 = [] := by rfl
lemma contrib_h2Exp4_0_458 : contrib (h2Exp 4) (S6.mk 12 3 0 0 9 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_459 : contrib (h2Exp 4) (S6.mk 12 3 0 6 3 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_460 : contrib (h2Exp 4) (S6.mk 12 3 2 0 5 6) 0 = [] := by rfl
lemma contrib_h2Exp4_0_461 : contrib (h2Exp 4) (S6.mk 12 3 2 0 11 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_462 : contrib (h2Exp 4) (S6.mk 12 3 2 6 5 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_463 : contrib (h2Exp 4) (S6.mk 12 3 4 0 1 8) 0 = [] := by rfl
lemma contrib_h2Exp4_0_464 : contrib (h2Exp 4) (S6.mk 12 3 4 0 7 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_465 : contrib (h2Exp 4) (S6.mk 12 3 4 6 1 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_466 : contrib (h2Exp 4) (S6.mk 12 3 6 0 3 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_467 : contrib (h2Exp 4) (S6.mk 12 3 8 0 5 0) 0 = [(S6.mk 8 0 1 0 4 0, 8, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_468 : contrib (h2Exp 4) (S6.mk 12 3 10 0 1 2) 0 = [(S6.mk 8 0 3 0 0 2, 8, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_469 : contrib (h2Exp 4) (S6.mk 12 4 1 4 2 5) 0 = [] := by rfl
lemma contrib_h2Exp4_0_470 : contrib (h2Exp 4) (S6.mk 12 4 3 4 4 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_471 : contrib (h2Exp 4) (S6.mk 12 4 5 4 0 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_472 : contrib (h2Exp 4) (S6.mk 12 5 0 2 5 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_473 : contrib (h2Exp 4) (S6.mk 12 5 2 2 1 6) 0 = [] := by rfl
lemma contrib_h2Exp4_0_474 : contrib (h2Exp 4) (S6.mk 12 5 2 2 7 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_475 : contrib (h2Exp 4) (S6.mk 12 5 2 8 1 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_476 : contrib (h2Exp 4) (S6.mk 12 5 4 2 3 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_477 : contrib (h2Exp 4) (S6.mk 12 5 8 2 1 0) 0 = [(S6.mk 8 2 1 2 0 0, 8, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_478 : contrib (h2Exp 4) (S6.mk 12 6 1 0 4 5) 0 = [] := by rfl
lemma contrib_h2Exp4_0_479 : contrib (h2Exp 4) (S6.mk 12 6 3 0 0 7) 0 = [] := by rfl
lemma contrib_h2Exp4_0_480 : contrib (h2Exp 4) (S6.mk 12 6 3 0 6 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_481 : contrib (h2Exp 4) (S6.mk 12 6 3 6 0 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_482 : contrib (h2Exp 4) (S6.mk 12 6 5 0 2 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_483 : contrib (h2Exp 4) (S6.mk 12 6 9 0 0 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_484 : contrib (h2Exp 4) (S6.mk 12 7 0 4 1 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_485 : contrib (h2Exp 4) (S6.mk 12 7 2 4 3 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_486 : contrib (h2Exp 4) (S6.mk 12 8 1 2 0 5) 0 = [] := by rfl
lemma contrib_h2Exp4_0_487 : contrib (h2Exp 4) (S6.mk 12 8 3 2 2 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_488 : contrib (h2Exp 4) (S6.mk 12 9 0 0 3 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_489 : contrib (h2Exp 4) (S6.mk 12 9 2 0 5 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_490 : contrib (h2Exp 4) (S6.mk 12 9 4 0 1 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_491 : contrib (h2Exp 4) (S6.mk 12 11 2 2 1 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_492 : contrib (h2Exp 4) (S6.mk 12 12 3 0 0 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_493 : contrib (h2Exp 4) (S6.mk 13 0 0 1 6 8) 0 = [] := by rfl
lemma contrib_h2Exp4_0_494 : contrib (h2Exp 4) (S6.mk 13 0 0 1 12 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_495 : contrib (h2Exp 4) (S6.mk 13 0 0 7 0 8) 0 = [] := by rfl
lemma contrib_h2Exp4_0_496 : contrib (h2Exp 4) (S6.mk 13 0 0 7 6 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_497 : contrib (h2Exp 4) (S6.mk 13 0 2 1 2 10) 0 = [] := by rfl
lemma contrib_h2Exp4_0_498 : contrib (h2Exp 4) (S6.mk 13 0 2 1 8 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_499 : contrib (h2Exp 4) (S6.mk 13 0 2 7 2 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_500 : contrib (h2Exp 4) (S6.mk 13 0 4 1 4 6) 0 = [] := by rfl
lemma contrib_h2Exp4_0_501 : contrib (h2Exp 4) (S6.mk 13 0 4 1 10 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_502 : contrib (h2Exp 4) (S6.mk 13 0 4 7 4 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_503 : contrib (h2Exp 4) (S6.mk 13 0 6 1 0 8) 0 = [(S6.mk 9 0 0 1 0 3, 9, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_504 : contrib (h2Exp 4) (S6.mk 13 0 6 1 6 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_505 : contrib (h2Exp 4) (S6.mk 13 0 6 7 0 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_506 : contrib (h2Exp 4) (S6.mk 13 0 8 1 2 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_507 : contrib (h2Exp 4) (S6.mk 13 0 10 1 4 0) 0 = [(S6.mk 8 0 1 0 4 0, 8, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_508 : contrib (h2Exp 4) (S6.mk 13 0 12 1 0 2) 0 = [(S6.mk 8 0 3 0 0 2, 8, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_509 : contrib (h2Exp 4) (S6.mk 13 1 1 5 5 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_510 : contrib (h2Exp 4) (S6.mk 13 1 3 5 1 5) 0 = [] := by rfl
lemma contrib_h2Exp4_0_511 : contrib (h2Exp 4) (S6.mk 13 1 5 5 3 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_512 : contrib (h2Exp 4) (S6.mk 13 2 0 3 2 8) 0 = [] := by rfl
lemma contrib_h2Exp4_0_513 : contrib (h2Exp 4) (S6.mk 13 2 0 3 8 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_514 : contrib (h2Exp 4) (S6.mk 13 2 0 9 2 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_515 : contrib (h2Exp 4) (S6.mk 13 2 2 3 4 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_516 : contrib (h2Exp 4) (S6.mk 13 2 4 3 0 6) 0 = [] := by rfl
lemma contrib_h2Exp4_0_517 : contrib (h2Exp 4) (S6.mk 13 2 4 3 6 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_518 : contrib (h2Exp 4) (S6.mk 13 2 4 9 0 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_519 : contrib (h2Exp 4) (S6.mk 13 2 6 3 2 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_520 : contrib (h2Exp 4) (S6.mk 13 2 10 3 0 0) 0 = [(S6.mk 8 2 1 2 0 0, 8, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_521 : contrib (h2Exp 4) (S6.mk 13 3 1 1 1 9) 0 = [] := by rfl
lemma contrib_h2Exp4_0_522 : contrib (h2Exp 4) (S6.mk 13 3 1 1 7 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_523 : contrib (h2Exp 4) (S6.mk 13 3 1 7 1 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_524 : contrib (h2Exp 4) (S6.mk 13 3 3 1 3 5) 0 = [] := by rfl
lemma contrib_h2Exp4_0_525 : contrib (h2Exp 4) (S6.mk 13 3 5 1 5 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_526 : contrib (h2Exp 4) (S6.mk 13 3 7 1 1 3) 0 = [(S6.mk 9 0 0 1 0 3, 9, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_527 : contrib (h2Exp 4) (S6.mk 13 4 0 5 4 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_528 : contrib (h2Exp 4) (S6.mk 13 4 2 5 0 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_529 : contrib (h2Exp 4) (S6.mk 13 4 4 5 2 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_530 : contrib (h2Exp 4) (S6.mk 13 5 1 3 3 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_531 : contrib (h2Exp 4) (S6.mk 13 5 5 3 1 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_532 : contrib (h2Exp 4) (S6.mk 13 6 0 1 0 8) 0 = [] := by rfl
lemma contrib_h2Exp4_0_533 : contrib (h2Exp 4) (S6.mk 13 6 0 1 6 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_534 : contrib (h2Exp 4) (S6.mk 13 6 0 7 0 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_535 : contrib (h2Exp 4) (S6.mk 13 6 2 1 2 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_536 : contrib (h2Exp 4) (S6.mk 13 6 4 1 4 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_537 : contrib (h2Exp 4) (S6.mk 13 6 6 1 0 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_538 : contrib (h2Exp 4) (S6.mk 13 8 0 3 2 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_539 : contrib (h2Exp 4) (S6.mk 13 8 4 3 0 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_540 : contrib (h2Exp 4) (S6.mk 13 9 1 1 1 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_541 : contrib (h2Exp 4) (S6.mk 13 12 0 1 0 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_542 : contrib (h2Exp 4) (S6.mk 14 0 1 2 4 7) 0 = [] := by rfl
lemma contrib_h2Exp4_0_543 : contrib (h2Exp 4) (S6.mk 14 0 1 2 10 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_544 : contrib (h2Exp 4) (S6.mk 14 0 1 8 4 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_545 : contrib (h2Exp 4) (S6.mk 14 0 3 2 0 9) 0 = [] := by rfl
lemma contrib_h2Exp4_0_546 : contrib (h2Exp 4) (S6.mk 14 0 3 2 6 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_547 : contrib (h2Exp 4) (S6.mk 14 0 3 8 0 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_548 : contrib (h2Exp 4) (S6.mk 14 0 5 2 2 5) 0 = [] := by rfl
lemma contrib_h2Exp4_0_549 : contrib (h2Exp 4) (S6.mk 14 0 7 2 4 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_550 : contrib (h2Exp 4) (S6.mk 14 0 9 2 0 3) 0 = [(S6.mk 9 0 0 1 0 3, 9, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_551 : contrib (h2Exp 4) (S6.mk 14 1 0 0 1 12) 0 = [] := by rfl
lemma contrib_h2Exp4_0_552 : contrib (h2Exp 4) (S6.mk 14 1 0 0 7 6) 0 = [] := by rfl
lemma contrib_h2Exp4_0_553 : contrib (h2Exp 4) (S6.mk 14 1 0 0 13 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_554 : contrib (h2Exp 4) (S6.mk 14 1 0 6 1 6) 0 = [] := by rfl
lemma contrib_h2Exp4_0_555 : contrib (h2Exp 4) (S6.mk 14 1 0 6 7 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_556 : contrib (h2Exp 4) (S6.mk 14 1 0 12 1 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_557 : contrib (h2Exp 4) (S6.mk 14 1 2 0 3 8) 0 = [] := by rfl
lemma contrib_h2Exp4_0_558 : contrib (h2Exp 4) (S6.mk 14 1 2 0 9 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_559 : contrib (h2Exp 4) (S6.mk 14 1 2 6 3 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_560 : contrib (h2Exp 4) (S6.mk 14 1 4 0 5 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_561 : contrib (h2Exp 4) (S6.mk 14 1 6 0 1 6) 0 = [(S6.mk 10 1 0 0 1 1, 10, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_562 : contrib (h2Exp 4) (S6.mk 14 1 6 0 7 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_563 : contrib (h2Exp 4) (S6.mk 14 1 6 6 1 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_564 : contrib (h2Exp 4) (S6.mk 14 1 8 0 3 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_565 : contrib (h2Exp 4) (S6.mk 14 1 12 0 1 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_566 : contrib (h2Exp 4) (S6.mk 14 2 1 4 0 7) 0 = [] := by rfl
lemma contrib_h2Exp4_0_567 : contrib (h2Exp 4) (S6.mk 14 2 1 4 6 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_568 : contrib (h2Exp 4) (S6.mk 14 2 1 10 0 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_569 : contrib (h2Exp 4) (S6.mk 14 2 3 4 2 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_570 : contrib (h2Exp 4) (S6.mk 14 2 7 4 0 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_571 : contrib (h2Exp 4) (S6.mk 14 3 0 2 3 6) 0 = [] := by rfl
lemma contrib_h2Exp4_0_572 : contrib (h2Exp 4) (S6.mk 14 3 0 2 9 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_573 : contrib (h2Exp 4) (S6.mk 14 3 0 8 3 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_574 : contrib (h2Exp 4) (S6.mk 14 3 2 2 5 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_575 : contrib (h2Exp 4) (S6.mk 14 3 4 2 1 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_576 : contrib (h2Exp 4) (S6.mk 14 3 6 2 3 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_577 : contrib (h2Exp 4) (S6.mk 14 4 1 0 2 7) 0 = [] := by rfl
lemma contrib_h2Exp4_0_578 : contrib (h2Exp 4) (S6.mk 14 4 1 0 8 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_579 : contrib (h2Exp 4) (S6.mk 14 4 1 6 2 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_580 : contrib (h2Exp 4) (S6.mk 14 4 3 0 4 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_581 : contrib (h2Exp 4) (S6.mk 14 4 5 0 0 5) 0 = [] := by rfl
lemma contrib_h2Exp4_0_582 : contrib (h2Exp 4) (S6.mk 14 4 7 0 2 1) 0 = [(S6.mk 10 1 0 0 1 1, 10, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_583 : contrib (h2Exp 4) (S6.mk 14 5 0 4 5 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_584 : contrib (h2Exp 4) (S6.mk 14 5 2 4 1 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_585 : contrib (h2Exp 4) (S6.mk 14 6 1 2 4 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_586 : contrib (h2Exp 4) (S6.mk 14 6 3 2 0 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_587 : contrib (h2Exp 4) (S6.mk 14 7 0 0 1 6) 0 = [] := by rfl
lemma contrib_h2Exp4_0_588 : contrib (h2Exp 4) (S6.mk 14 7 0 0 7 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_589 : contrib (h2Exp 4) (S6.mk 14 7 0 6 1 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_590 : contrib (h2Exp 4) (S6.mk 14 7 2 0 3 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_591 : contrib (h2Exp 4) (S6.mk 14 7 6 0 1 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_592 : contrib (h2Exp 4) (S6.mk 14 8 1 4 0 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_593 : contrib (h2Exp 4) (S6.mk 14 9 0 2 3 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_594 : contrib (h2Exp 4) (S6.mk 14 10 1 0 2 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_595 : contrib (h2Exp 4) (S6.mk 14 13 0 0 1 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_596 : contrib (h2Exp 4) (S6.mk 15 0 0 3 0 10) 0 = [] := by rfl
lemma contrib_h2Exp4_0_597 : contrib (h2Exp 4) (S6.mk 15 0 0 3 6 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_598 : contrib (h2Exp 4) (S6.mk 15 0 2 3 2 6) 0 = [] := by rfl
lemma contrib_h2Exp4_0_599 : contrib (h2Exp 4) (S6.mk 15 0 2 3 8 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_600 : contrib (h2Exp 4) (S6.mk 15 0 2 9 2 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_601 : contrib (h2Exp 4) (S6.mk 15 0 4 3 4 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_602 : contrib (h2Exp 4) (S6.mk 15 0 6 3 0 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_603 : contrib (h2Exp 4) (S6.mk 15 0 8 3 2 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_604 : contrib (h2Exp 4) (S6.mk 15 1 1 1 5 5) 0 = [] := by rfl
lemma contrib_h2Exp4_0_605 : contrib (h2Exp 4) (S6.mk 15 1 3 1 1 7) 0 = [] := by rfl
lemma contrib_h2Exp4_0_606 : contrib (h2Exp 4) (S6.mk 15 1 3 1 7 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_607 : contrib (h2Exp 4) (S6.mk 15 1 3 7 1 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_608 : contrib (h2Exp 4) (S6.mk 15 1 5 1 3 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_609 : contrib (h2Exp 4) (S6.mk 15 1 9 1 1 1) 0 = [(S6.mk 10 1 0 0 1 1, 10, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp4_0_610 : contrib (h2Exp 4) (S6.mk 15 2 0 5 2 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_611 : contrib (h2Exp 4) (S6.mk 15 2 2 5 4 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_612 : contrib (h2Exp 4) (S6.mk 15 2 4 5 0 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_613 : contrib (h2Exp 4) (S6.mk 15 3 1 3 1 5) 0 = [] := by rfl
lemma contrib_h2Exp4_0_614 : contrib (h2Exp 4) (S6.mk 15 3 3 3 3 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_615 : contrib (h2Exp 4) (S6.mk 15 4 0 1 4 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_616 : contrib (h2Exp 4) (S6.mk 15 4 2 1 0 6) 0 = [] := by rfl
lemma contrib_h2Exp4_0_617 : contrib (h2Exp 4) (S6.mk 15 4 2 1 6 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_618 : contrib (h2Exp 4) (S6.mk 15 4 2 7 0 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_619 : contrib (h2Exp 4) (S6.mk 15 4 4 1 2 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_620 : contrib (h2Exp 4) (S6.mk 15 4 8 1 0 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_621 : contrib (h2Exp 4) (S6.mk 15 6 0 3 0 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_622 : contrib (h2Exp 4) (S6.mk 15 6 2 3 2 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_623 : contrib (h2Exp 4) (S6.mk 15 7 3 1 1 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_624 : contrib (h2Exp 4) (S6.mk 15 10 2 1 0 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_625 : contrib (h2Exp 4) (S6.mk 16 0 1 4 4 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_626 : contrib (h2Exp 4) (S6.mk 16 0 3 4 0 5) 0 = [] := by rfl
lemma contrib_h2Exp4_0_627 : contrib (h2Exp 4) (S6.mk 16 0 5 4 2 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_628 : contrib (h2Exp 4) (S6.mk 16 1 0 2 1 8) 0 = [] := by rfl
lemma contrib_h2Exp4_0_629 : contrib (h2Exp 4) (S6.mk 16 1 0 2 7 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_630 : contrib (h2Exp 4) (S6.mk 16 1 0 8 1 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_631 : contrib (h2Exp 4) (S6.mk 16 1 2 2 3 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_632 : contrib (h2Exp 4) (S6.mk 16 1 4 2 5 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_633 : contrib (h2Exp 4) (S6.mk 16 1 6 2 1 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_634 : contrib (h2Exp 4) (S6.mk 16 2 1 0 0 9) 0 = [] := by rfl
lemma contrib_h2Exp4_0_635 : contrib (h2Exp 4) (S6.mk 16 2 1 0 6 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_636 : contrib (h2Exp 4) (S6.mk 16 2 1 6 0 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_637 : contrib (h2Exp 4) (S6.mk 16 2 3 0 2 5) 0 = [] := by rfl
lemma contrib_h2Exp4_0_638 : contrib (h2Exp 4) (S6.mk 16 2 5 0 4 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_639 : contrib (h2Exp 4) (S6.mk 16 2 7 0 0 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_640 : contrib (h2Exp 4) (S6.mk 16 3 0 4 3 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_641 : contrib (h2Exp 4) (S6.mk 16 3 4 4 1 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_642 : contrib (h2Exp 4) (S6.mk 16 4 1 2 2 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_643 : contrib (h2Exp 4) (S6.mk 16 4 5 2 0 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_644 : contrib (h2Exp 4) (S6.mk 16 5 0 0 5 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_645 : contrib (h2Exp 4) (S6.mk 16 5 2 0 1 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_646 : contrib (h2Exp 4) (S6.mk 16 5 4 0 3 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_647 : contrib (h2Exp 4) (S6.mk 16 7 0 2 1 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_648 : contrib (h2Exp 4) (S6.mk 16 8 1 0 0 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_649 : contrib (h2Exp 4) (S6.mk 17 0 0 5 0 6) 0 = [] := by rfl
lemma contrib_h2Exp4_0_650 : contrib (h2Exp 4) (S6.mk 17 0 0 5 6 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_651 : contrib (h2Exp 4) (S6.mk 17 0 0 11 0 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_652 : contrib (h2Exp 4) (S6.mk 17 0 2 5 2 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_653 : contrib (h2Exp 4) (S6.mk 17 0 6 5 0 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_654 : contrib (h2Exp 4) (S6.mk 17 1 1 3 5 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_655 : contrib (h2Exp 4) (S6.mk 17 1 3 3 1 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_656 : contrib (h2Exp 4) (S6.mk 17 2 0 1 2 6) 0 = [] := by rfl
lemma contrib_h2Exp4_0_657 : contrib (h2Exp 4) (S6.mk 17 2 0 1 8 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_658 : contrib (h2Exp 4) (S6.mk 17 2 0 7 2 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_659 : contrib (h2Exp 4) (S6.mk 17 2 2 1 4 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_660 : contrib (h2Exp 4) (S6.mk 17 2 4 1 0 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_661 : contrib (h2Exp 4) (S6.mk 17 2 6 1 2 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_662 : contrib (h2Exp 4) (S6.mk 17 3 1 5 1 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_663 : contrib (h2Exp 4) (S6.mk 17 4 0 3 4 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_664 : contrib (h2Exp 4) (S6.mk 17 4 2 3 0 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_665 : contrib (h2Exp 4) (S6.mk 17 5 1 1 3 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_666 : contrib (h2Exp 4) (S6.mk 17 6 0 5 0 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_667 : contrib (h2Exp 4) (S6.mk 17 8 0 1 2 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_668 : contrib (h2Exp 4) (S6.mk 18 0 1 0 4 5) 0 = [] := by rfl
lemma contrib_h2Exp4_0_669 : contrib (h2Exp 4) (S6.mk 18 0 3 0 0 7) 0 = [] := by rfl
lemma contrib_h2Exp4_0_670 : contrib (h2Exp 4) (S6.mk 18 0 3 0 6 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_671 : contrib (h2Exp 4) (S6.mk 18 0 3 6 0 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_672 : contrib (h2Exp 4) (S6.mk 18 0 5 0 2 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_673 : contrib (h2Exp 4) (S6.mk 18 0 9 0 0 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_674 : contrib (h2Exp 4) (S6.mk 18 1 0 4 1 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_675 : contrib (h2Exp 4) (S6.mk 18 1 2 4 3 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_676 : contrib (h2Exp 4) (S6.mk 18 2 1 2 0 5) 0 = [] := by rfl
lemma contrib_h2Exp4_0_677 : contrib (h2Exp 4) (S6.mk 18 2 3 2 2 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_678 : contrib (h2Exp 4) (S6.mk 18 3 0 0 3 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_679 : contrib (h2Exp 4) (S6.mk 18 3 2 0 5 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_680 : contrib (h2Exp 4) (S6.mk 18 3 4 0 1 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_681 : contrib (h2Exp 4) (S6.mk 18 5 2 2 1 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_682 : contrib (h2Exp 4) (S6.mk 18 6 3 0 0 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_683 : contrib (h2Exp 4) (S6.mk 19 0 0 1 0 8) 0 = [] := by rfl
lemma contrib_h2Exp4_0_684 : contrib (h2Exp 4) (S6.mk 19 0 0 1 6 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_685 : contrib (h2Exp 4) (S6.mk 19 0 0 7 0 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_686 : contrib (h2Exp 4) (S6.mk 19 0 2 1 2 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_687 : contrib (h2Exp 4) (S6.mk 19 0 4 1 4 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_688 : contrib (h2Exp 4) (S6.mk 19 0 6 1 0 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_689 : contrib (h2Exp 4) (S6.mk 19 2 0 3 2 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_690 : contrib (h2Exp 4) (S6.mk 19 2 4 3 0 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_691 : contrib (h2Exp 4) (S6.mk 19 3 1 1 1 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_692 : contrib (h2Exp 4) (S6.mk 19 6 0 1 0 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_693 : contrib (h2Exp 4) (S6.mk 20 0 1 2 4 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_694 : contrib (h2Exp 4) (S6.mk 20 0 3 2 0 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_695 : contrib (h2Exp 4) (S6.mk 20 1 0 0 1 6) 0 = [] := by rfl
lemma contrib_h2Exp4_0_696 : contrib (h2Exp 4) (S6.mk 20 1 0 0 7 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_697 : contrib (h2Exp 4) (S6.mk 20 1 0 6 1 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_698 : contrib (h2Exp 4) (S6.mk 20 1 2 0 3 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_699 : contrib (h2Exp 4) (S6.mk 20 1 6 0 1 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_700 : contrib (h2Exp 4) (S6.mk 20 2 1 4 0 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_701 : contrib (h2Exp 4) (S6.mk 20 3 0 2 3 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_702 : contrib (h2Exp 4) (S6.mk 20 4 1 0 2 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_703 : contrib (h2Exp 4) (S6.mk 20 7 0 0 1 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_704 : contrib (h2Exp 4) (S6.mk 21 0 0 3 0 4) 0 = [] := by rfl
lemma contrib_h2Exp4_0_705 : contrib (h2Exp 4) (S6.mk 21 0 2 3 2 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_706 : contrib (h2Exp 4) (S6.mk 21 1 3 1 1 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_707 : contrib (h2Exp 4) (S6.mk 21 4 2 1 0 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_708 : contrib (h2Exp 4) (S6.mk 22 1 0 2 1 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_709 : contrib (h2Exp 4) (S6.mk 22 2 1 0 0 3) 0 = [] := by rfl
lemma contrib_h2Exp4_0_710 : contrib (h2Exp 4) (S6.mk 23 0 0 5 0 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_711 : contrib (h2Exp 4) (S6.mk 23 2 0 1 2 0) 0 = [] := by rfl
lemma contrib_h2Exp4_0_712 : contrib (h2Exp 4) (S6.mk 24 0 3 0 0 1) 0 = [] := by rfl
lemma contrib_h2Exp4_0_713 : contrib (h2Exp 4) (S6.mk 25 0 0 1 0 2) 0 = [] := by rfl
lemma contrib_h2Exp4_0_714 : contrib (h2Exp 4) (S6.mk 26 1 0 0 1 0) 0 = [] := by rfl

lemma contrib0_cExp3_0 : contrib0 (cExp 3) (S6.mk 0 0 9 6 0 13) = [] := by rfl
lemma contrib0_cExp3_1 : contrib0 (cExp 3) (S6.mk 0 0 9 6 6 7) = [] := by rfl
lemma contrib0_cExp3_2 : contrib0 (cExp 3) (S6.mk 0 0 9 6 12 1) = [] := by rfl
lemma contrib0_cExp3_3 : contrib0 (cExp 3) (S6.mk 0 0 9 12 0 7) = [] := by rfl
lemma contrib0_cExp3_4 : contrib0 (cExp 3) (S6.mk 0 0 9 12 6 1) = [] := by rfl
lemma contrib0_cExp3_5 : contrib0 (cExp 3) (S6.mk 0 0 9 18 0 1) = [] := by rfl
lemma contrib0_cExp3_6 : contrib0 (cExp 3) (S6.mk 0 0 11 6 8 3) = [] := by rfl
lemma contrib0_cExp3_7 : contrib0 (cExp 3) (S6.mk 0 0 11 12 2 3) = [] := by rfl
lemma contrib0_cExp3_8 : contrib0 (cExp 3) (S6.mk 0 0 15 6 0 7) = [] := by rfl
lemma contrib0_cExp3_9 : contrib0 (cExp 3) (S6.mk 0 0 15 6 6 1) = [] := by rfl
lemma contrib0_cExp3_10 : contrib0 (cExp 3) (S6.mk 0 0 17 6 2 3) = [] := by rfl
lemma contrib0_cExp3_11 : contrib0 (cExp 3) (S6.mk 0 0 21 6 0 1) = [] := by rfl
lemma contrib0_cExp3_12 : contrib0 (cExp 3) (S6.mk 0 1 12 4 1 10) = [] := by rfl
lemma contrib0_cExp3_13 : contrib0 (cExp 3) (S6.mk 0 1 14 4 3 6) = [] := by rfl
lemma contrib0_cExp3_14 : contrib0 (cExp 3) (S6.mk 0 1 16 4 5 2) = [] := by rfl
lemma contrib0_cExp3_15 : contrib0 (cExp 3) (S6.mk 0 1 18 4 1 4) = [] := by rfl
lemma contrib0_cExp3_16 : contrib0 (cExp 3) (S6.mk 0 2 11 2 4 9) = [] := by rfl
lemma contrib0_cExp3_17 : contrib0 (cExp 3) (S6.mk 0 2 11 2 10 3) = [] := by rfl
lemma contrib0_cExp3_18 : contrib0 (cExp 3) (S6.mk 0 2 11 8 4 3) = [] := by rfl
lemma contrib0_cExp3_19 : contrib0 (cExp 3) (S6.mk 0 2 13 2 0 11) = [] := by rfl
lemma contrib0_cExp3_20 : contrib0 (cExp 3) (S6.mk 0 2 15 2 2 7) = [] := by rfl
lemma contrib0_cExp3_21 : contrib0 (cExp 3) (S6.mk 0 2 17 2 4 3) = [] := by rfl
lemma contrib0_cExp3_22 : contrib0 (cExp 3) (S6.mk 0 2 19 2 0 5) = [] := by rfl
lemma contrib0_cExp3_23 : contrib0 (cExp 3) (S6.mk 0 3 10 6 1 8) = [] := by rfl
lemma contrib0_cExp3_24 : contrib0 (cExp 3) (S6.mk 0 3 10 12 1 2) = [] := by rfl
lemma contrib0_cExp3_25 : contrib0 (cExp 3) (S6.mk 0 3 12 6 3 4) = [] := by rfl
lemma contrib0_cExp3_26 : contrib0 (cExp 3) (S6.mk 0 3 16 6 1 2) = [] := by rfl
lemma contrib0_cExp3_27 : contrib0 (cExp 3) (S6.mk 0 4 11 4 6 3) = [] := by rfl
lemma contrib0_cExp3_28 : contrib0 (cExp 3) (S6.mk 0 4 13 4 2 5) = [] := by rfl
lemma contrib0_cExp3_29 : contrib0 (cExp 3) (S6.mk 0 4 17 4 0 3) = [] := by rfl
lemma contrib0_cExp3_30 : contrib0 (cExp 3) (S6.mk 0 5 10 2 3 8) = [] := by rfl
lemma contrib0_cExp3_31 : contrib0 (cExp 3) (S6.mk 0 5 12 2 5 4) = [] := by rfl
lemma contrib0_cExp3_32 : contrib0 (cExp 3) (S6.mk 0 5 14 2 1 6) = [] := by rfl
lemma contrib0_cExp3_33 : contrib0 (cExp 3) (S6.mk 0 5 16 2 3 2) = [] := by rfl
lemma contrib0_cExp3_34 : contrib0 (cExp 3) (S6.mk 0 6 9 6 0 7) = [] := by rfl
lemma contrib0_cExp3_35 : contrib0 (cExp 3) (S6.mk 0 6 9 6 6 1) = [] := by rfl
lemma contrib0_cExp3_36 : contrib0 (cExp 3) (S6.mk 0 6 9 12 0 1) = [] := by rfl
lemma contrib0_cExp3_37 : contrib0 (cExp 3) (S6.mk 0 6 11 6 2 3) = [] := by rfl
lemma contrib0_cExp3_38 : contrib0 (cExp 3) (S6.mk 0 7 10 4 5 2) = [] := by rfl
lemma contrib0_cExp3_39 : contrib0 (cExp 3) (S6.mk 0 7 12 4 1 4) = [] := by rfl
lemma contrib0_cExp3_40 : contrib0 (cExp 3) (S6.mk 0 8 11 2 4 3) = [] := by rfl
lemma contrib0_cExp3_41 : contrib0 (cExp 3) (S6.mk 0 8 13 2 0 5) = [] := by rfl
lemma contrib0_cExp3_42 : contrib0 (cExp 3) (S6.mk 0 12 9 6 0 1) = [] := by rfl
lemma contrib0_cExp3_43 : contrib0 (cExp 3) (S6.mk 1 0 12 7 0 8) = [] := by rfl
lemma contrib0_cExp3_44 : contrib0 (cExp 3) (S6.mk 1 0 12 7 6 2) = [] := by rfl
lemma contrib0_cExp3_45 : contrib0 (cExp 3) (S6.mk 1 0 14 7 2 4) = [] := by rfl
lemma contrib0_cExp3_46 : contrib0 (cExp 3) (S6.mk 1 0 18 7 0 2) = [] := by rfl
lemma contrib0_cExp3_47 : contrib0 (cExp 3) (S6.mk 1 1 13 5 5 3) = [] := by rfl
lemma contrib0_cExp3_48 : contrib0 (cExp 3) (S6.mk 1 1 15 5 1 5) = [] := by rfl
lemma contrib0_cExp3_49 : contrib0 (cExp 3) (S6.mk 1 2 12 3 2 8) = [] := by rfl
lemma contrib0_cExp3_50 : contrib0 (cExp 3) (S6.mk 1 2 12 9 2 2) = [] := by rfl
lemma contrib0_cExp3_51 : contrib0 (cExp 3) (S6.mk 1 2 14 3 4 4) = [] := by rfl
lemma contrib0_cExp3_52 : contrib0 (cExp 3) (S6.mk 1 2 18 3 2 2) = [] := by rfl
lemma contrib0_cExp3_53 : contrib0 (cExp 3) (S6.mk 1 3 7 1 7 9) = [(S6.mk 0 2 1 0 1 9, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_54 : contrib0 (cExp 3) (S6.mk 1 3 7 1 13 3) = [(S6.mk 0 2 1 0 7 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_55 : contrib0 (cExp 3) (S6.mk 1 3 7 7 7 3) = [(S6.mk 0 2 1 6 1 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_56 : contrib0 (cExp 3) (S6.mk 1 3 9 1 3 11) = [] := by rfl
lemma contrib0_cExp3_57 : contrib0 (cExp 3) (S6.mk 1 3 9 1 9 5) = [(S6.mk 0 2 3 0 3 5, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_58 : contrib0 (cExp 3) (S6.mk 1 3 9 7 3 5) = [] := by rfl
lemma contrib0_cExp3_59 : contrib0 (cExp 3) (S6.mk 1 3 11 1 5 7) = [] := by rfl
lemma contrib0_cExp3_60 : contrib0 (cExp 3) (S6.mk 1 3 11 1 11 1) = [(S6.mk 0 2 5 0 5 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_61 : contrib0 (cExp 3) (S6.mk 1 3 11 7 5 1) = [] := by rfl
lemma contrib0_cExp3_62 : contrib0 (cExp 3) (S6.mk 1 3 13 1 1 9) = [] := by rfl
lemma contrib0_cExp3_63 : contrib0 (cExp 3) (S6.mk 1 3 13 1 7 3) = [(S6.mk 0 2 7 0 1 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_64 : contrib0 (cExp 3) (S6.mk 1 3 13 7 1 3) = [] := by rfl
lemma contrib0_cExp3_65 : contrib0 (cExp 3) (S6.mk 1 3 15 1 3 5) = [] := by rfl
lemma contrib0_cExp3_66 : contrib0 (cExp 3) (S6.mk 1 3 17 1 5 1) = [] := by rfl
lemma contrib0_cExp3_67 : contrib0 (cExp 3) (S6.mk 1 4 8 5 6 4) = [(S6.mk 0 0 1 4 5 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 3 2 4 0 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_68 : contrib0 (cExp 3) (S6.mk 1 4 10 5 2 6) = [(S6.mk 0 0 3 4 1 5, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_69 : contrib0 (cExp 3) (S6.mk 1 4 12 5 4 2) = [(S6.mk 0 0 5 4 3 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_70 : contrib0 (cExp 3) (S6.mk 1 5 7 3 3 9) = [(S6.mk 0 1 0 2 2 8, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_71 : contrib0 (cExp 3) (S6.mk 1 5 7 3 9 3) = [(S6.mk 0 1 0 2 8 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 4 1 2 3 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_72 : contrib0 (cExp 3) (S6.mk 1 5 7 9 3 3) = [(S6.mk 0 1 0 8 2 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_73 : contrib0 (cExp 3) (S6.mk 1 5 9 3 5 5) = [(S6.mk 0 1 2 2 4 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_74 : contrib0 (cExp 3) (S6.mk 1 5 11 3 1 7) = [(S6.mk 0 1 4 2 0 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_75 : contrib0 (cExp 3) (S6.mk 1 5 11 3 7 1) = [(S6.mk 0 1 4 2 6 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 4 5 2 1 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_76 : contrib0 (cExp 3) (S6.mk 1 5 11 9 1 1) = [(S6.mk 0 1 4 8 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_77 : contrib0 (cExp 3) (S6.mk 1 5 13 3 3 3) = [(S6.mk 0 1 6 2 2 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_78 : contrib0 (cExp 3) (S6.mk 1 5 17 3 1 1) = [(S6.mk 0 1 10 2 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_79 : contrib0 (cExp 3) (S6.mk 1 6 6 1 6 8) = [(S6.mk 0 5 0 0 0 8, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_80 : contrib0 (cExp 3) (S6.mk 1 6 6 1 12 2) = [(S6.mk 0 5 0 0 6 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_81 : contrib0 (cExp 3) (S6.mk 1 6 6 7 6 2) = [(S6.mk 0 5 0 6 0 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_82 : contrib0 (cExp 3) (S6.mk 1 6 8 1 2 10) = [(S6.mk 0 2 1 0 1 9, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_83 : contrib0 (cExp 3) (S6.mk 1 6 8 1 8 4) = [(S6.mk 0 2 1 0 7 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 5 2 0 2 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_84 : contrib0 (cExp 3) (S6.mk 1 6 8 7 2 4) = [(S6.mk 0 2 1 6 1 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_85 : contrib0 (cExp 3) (S6.mk 1 6 10 1 4 6) = [(S6.mk 0 2 3 0 3 5, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_86 : contrib0 (cExp 3) (S6.mk 1 6 10 1 10 0) = [(S6.mk 0 5 4 0 4 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_87 : contrib0 (cExp 3) (S6.mk 1 6 10 7 4 0) = [] := by rfl
lemma contrib0_cExp3_88 : contrib0 (cExp 3) (S6.mk 1 6 12 1 6 2) = [(S6.mk 0 2 5 0 5 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 5 6 0 0 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_89 : contrib0 (cExp 3) (S6.mk 1 6 14 1 2 4) = [(S6.mk 0 2 7 0 1 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_90 : contrib0 (cExp 3) (S6.mk 1 7 7 5 5 3) = [(S6.mk 0 3 0 4 4 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_91 : contrib0 (cExp 3) (S6.mk 1 7 9 5 1 5) = [(S6.mk 0 3 2 4 0 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_92 : contrib0 (cExp 3) (S6.mk 1 7 11 5 3 1) = [(S6.mk 0 3 4 4 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_93 : contrib0 (cExp 3) (S6.mk 1 8 6 3 2 8) = [] := by rfl
lemma contrib0_cExp3_94 : contrib0 (cExp 3) (S6.mk 1 8 6 3 8 2) = [(S6.mk 0 7 0 2 2 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_95 : contrib0 (cExp 3) (S6.mk 1 8 6 9 2 2) = [] := by rfl
lemma contrib0_cExp3_96 : contrib0 (cExp 3) (S6.mk 1 8 8 3 4 4) = [(S6.mk 0 4 1 2 3 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_97 : contrib0 (cExp 3) (S6.mk 1 8 10 3 6 0) = [(S6.mk 0 7 4 2 0 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_98 : contrib0 (cExp 3) (S6.mk 1 8 12 3 2 2) = [(S6.mk 0 4 5 2 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_99 : contrib0 (cExp 3) (S6.mk 1 9 7 1 1 9) = [(S6.mk 0 5 0 0 0 8, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_100 : contrib0 (cExp 3) (S6.mk 1 9 9 1 3 5) = [(S6.mk 0 5 2 0 2 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_101 : contrib0 (cExp 3) (S6.mk 1 9 11 1 5 1) = [(S6.mk 0 5 4 0 4 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_102 : contrib0 (cExp 3) (S6.mk 1 9 13 1 1 3) = [(S6.mk 0 5 6 0 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_103 : contrib0 (cExp 3) (S6.mk 1 10 6 5 4 2) = [] := by rfl
lemma contrib0_cExp3_104 : contrib0 (cExp 3) (S6.mk 1 10 10 5 2 0) = [] := by rfl
lemma contrib0_cExp3_105 : contrib0 (cExp 3) (S6.mk 1 11 7 3 3 3) = [(S6.mk 0 7 0 2 2 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_106 : contrib0 (cExp 3) (S6.mk 1 11 11 3 1 1) = [(S6.mk 0 7 4 2 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_107 : contrib0 (cExp 3) (S6.mk 1 12 8 1 2 4) = [(S6.mk 0 8 1 0 1 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_108 : contrib0 (cExp 3) (S6.mk 1 14 6 3 2 2) = [] := by rfl
lemma contrib0_cExp3_109 : contrib0 (cExp 3) (S6.mk 2 0 9 2 6 9) = [] := by rfl
lemma contrib0_cExp3_110 : contrib0 (cExp 3) (S6.mk 2 0 9 8 6 3) = [] := by rfl
lemma contrib0_cExp3_111 : contrib0 (cExp 3) (S6.mk 2 0 11 2 2 11) = [] := by rfl
lemma contrib0_cExp3_112 : contrib0 (cExp 3) (S6.mk 2 0 11 8 2 5) = [] := by rfl
lemma contrib0_cExp3_113 : contrib0 (cExp 3) (S6.mk 2 0 13 2 4 7) = [] := by rfl
lemma contrib0_cExp3_114 : contrib0 (cExp 3) (S6.mk 2 0 13 2 10 1) = [] := by rfl
lemma contrib0_cExp3_115 : contrib0 (cExp 3) (S6.mk 2 0 15 2 6 3) = [] := by rfl
lemma contrib0_cExp3_116 : contrib0 (cExp 3) (S6.mk 2 0 17 2 2 5) = [] := by rfl
lemma contrib0_cExp3_117 : contrib0 (cExp 3) (S6.mk 2 1 12 6 1 6) = [(S6.mk 0 0 3 4 1 5, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_118 : contrib0 (cExp 3) (S6.mk 2 1 14 6 3 2) = [(S6.mk 0 0 5 4 3 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_119 : contrib0 (cExp 3) (S6.mk 2 2 9 4 2 9) = [(S6.mk 0 1 0 2 2 8, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_120 : contrib0 (cExp 3) (S6.mk 2 2 9 4 8 3) = [(S6.mk 1 1 3 3 2 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 0 2 8 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_121 : contrib0 (cExp 3) (S6.mk 2 2 9 10 2 3) = [(S6.mk 0 1 0 8 2 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_122 : contrib0 (cExp 3) (S6.mk 2 2 11 4 4 5) = [(S6.mk 0 1 2 2 4 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_123 : contrib0 (cExp 3) (S6.mk 2 2 13 4 6 1) = [(S6.mk 1 1 7 3 0 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 4 2 6 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_124 : contrib0 (cExp 3) (S6.mk 2 2 15 4 2 3) = [(S6.mk 0 1 6 2 2 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_125 : contrib0 (cExp 3) (S6.mk 2 3 8 2 5 8) = [] := by rfl
lemma contrib0_cExp3_126 : contrib0 (cExp 3) (S6.mk 2 3 8 2 11 2) = [(S6.mk 1 2 2 1 5 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_127 : contrib0 (cExp 3) (S6.mk 2 3 8 8 5 2) = [] := by rfl
lemma contrib0_cExp3_128 : contrib0 (cExp 3) (S6.mk 2 3 10 2 1 10) = [(S6.mk 0 2 1 0 1 9, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_129 : contrib0 (cExp 3) (S6.mk 2 3 10 2 7 4) = [(S6.mk 1 2 4 1 1 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 1 0 7 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_130 : contrib0 (cExp 3) (S6.mk 2 3 12 2 3 6) = [(S6.mk 0 2 3 0 3 5, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_131 : contrib0 (cExp 3) (S6.mk 2 3 14 2 5 2) = [(S6.mk 0 2 5 0 5 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_132 : contrib0 (cExp 3) (S6.mk 2 3 16 2 1 4) = [(S6.mk 0 2 7 0 1 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_133 : contrib0 (cExp 3) (S6.mk 2 4 7 6 2 7) = [(S6.mk 1 0 0 5 1 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_134 : contrib0 (cExp 3) (S6.mk 2 4 7 6 8 1) = [(S6.mk 1 0 0 5 7 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 3 1 5 2 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_135 : contrib0 (cExp 3) (S6.mk 2 4 9 6 4 3) = [(S6.mk 1 0 2 5 3 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 3 0 4 4 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_136 : contrib0 (cExp 3) (S6.mk 2 4 13 6 2 1) = [(S6.mk 1 0 6 5 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 3 4 4 2 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_137 : contrib0 (cExp 3) (S6.mk 2 5 8 4 7 2) = [(S6.mk 1 1 1 3 6 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 4 2 3 1 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_138 : contrib0 (cExp 3) (S6.mk 2 5 14 4 1 2) = [(S6.mk 1 1 7 3 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 4 5 2 1 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_139 : contrib0 (cExp 3) (S6.mk 2 6 7 2 10 1) = [(S6.mk 1 2 0 1 9 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 5 1 1 4 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_140 : contrib0 (cExp 3) (S6.mk 2 6 7 8 4 1) = [(S6.mk 1 2 0 7 3 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_141 : contrib0 (cExp 3) (S6.mk 2 6 9 2 6 3) = [(S6.mk 1 2 2 1 5 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 5 3 1 0 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 5 0 0 6 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_142 : contrib0 (cExp 3) (S6.mk 2 6 11 2 2 5) = [(S6.mk 1 2 4 1 1 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 5 2 0 2 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_143 : contrib0 (cExp 3) (S6.mk 2 6 13 2 4 1) = [(S6.mk 1 2 6 1 3 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 5 4 0 4 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_144 : contrib0 (cExp 3) (S6.mk 2 7 6 6 1 6) = [] := by rfl
lemma contrib0_cExp3_145 : contrib0 (cExp 3) (S6.mk 2 7 6 6 7 0) = [(S6.mk 1 6 0 5 1 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_146 : contrib0 (cExp 3) (S6.mk 2 7 6 12 1 0) = [] := by rfl
lemma contrib0_cExp3_147 : contrib0 (cExp 3) (S6.mk 2 7 8 6 3 2) = [(S6.mk 1 3 1 5 2 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_148 : contrib0 (cExp 3) (S6.mk 2 9 6 2 3 6) = [] := by rfl
lemma contrib0_cExp3_149 : contrib0 (cExp 3) (S6.mk 2 9 6 2 9 0) = [(S6.mk 1 8 0 1 3 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_150 : contrib0 (cExp 3) (S6.mk 2 9 6 8 3 0) = [] := by rfl
lemma contrib0_cExp3_151 : contrib0 (cExp 3) (S6.mk 2 9 8 2 5 2) = [(S6.mk 1 5 1 1 4 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_152 : contrib0 (cExp 3) (S6.mk 2 9 12 2 3 0) = [] := by rfl
lemma contrib0_cExp3_153 : contrib0 (cExp 3) (S6.mk 2 10 7 6 2 1) = [(S6.mk 1 6 0 5 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_154 : contrib0 (cExp 3) (S6.mk 2 11 6 4 5 0) = [] := by rfl
lemma contrib0_cExp3_155 : contrib0 (cExp 3) (S6.mk 2 11 8 4 1 2) = [(S6.mk 1 7 1 3 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_156 : contrib0 (cExp 3) (S6.mk 2 12 7 2 4 1) = [(S6.mk 1 8 0 1 3 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_157 : contrib0 (cExp 3) (S6.mk 2 15 6 2 3 0) = [] := by rfl
lemma contrib0_cExp3_158 : contrib0 (cExp 3) (S6.mk 3 0 12 3 6 4) = [] := by rfl
lemma contrib0_cExp3_159 : contrib0 (cExp 3) (S6.mk 3 1 9 1 1 13) = [] := by rfl
lemma contrib0_cExp3_160 : contrib0 (cExp 3) (S6.mk 3 1 9 1 7 7) = [(S6.mk 2 0 3 0 1 7, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_161 : contrib0 (cExp 3) (S6.mk 3 1 9 1 13 1) = [(S6.mk 2 0 3 0 7 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_162 : contrib0 (cExp 3) (S6.mk 3 1 9 7 1 7) = [(S6.mk 1 0 0 5 1 6, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_163 : contrib0 (cExp 3) (S6.mk 3 1 9 7 7 1) = [(S6.mk 2 0 3 6 1 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 0 0 5 7 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_164 : contrib0 (cExp 3) (S6.mk 3 1 9 13 1 1) = [(S6.mk 1 0 0 11 1 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_165 : contrib0 (cExp 3) (S6.mk 3 1 15 1 7 1) = [(S6.mk 2 0 9 0 1 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_166 : contrib0 (cExp 3) (S6.mk 3 3 11 3 5 3) = [(S6.mk 1 2 2 1 5 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_167 : contrib0 (cExp 3) (S6.mk 3 3 15 3 3 1) = [(S6.mk 1 2 6 1 3 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_168 : contrib0 (cExp 3) (S6.mk 4 0 9 4 6 5) = [(S6.mk 0 0 3 4 1 5, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_169 : contrib0 (cExp 3) (S6.mk 4 0 11 4 2 7) = [] := by rfl
lemma contrib0_cExp3_170 : contrib0 (cExp 3) (S6.mk 4 0 11 4 8 1) = [(S6.mk 0 0 5 4 3 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_171 : contrib0 (cExp 3) (S6.mk 4 0 11 10 2 1) = [] := by rfl
lemma contrib0_cExp3_172 : contrib0 (cExp 3) (S6.mk 4 0 17 4 2 1) = [] := by rfl
lemma contrib0_cExp3_173 : contrib0 (cExp 3) (S6.mk 4 1 6 2 7 8) = [(S6.mk 0 1 0 2 2 8, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 0 1 1 8, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_174 : contrib0 (cExp 3) (S6.mk 4 1 6 2 13 2) = [(S6.mk 0 1 0 2 8 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 0 1 7 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_175 : contrib0 (cExp 3) (S6.mk 4 1 6 8 7 2) = [(S6.mk 0 1 0 8 2 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 0 7 1 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_176 : contrib0 (cExp 3) (S6.mk 4 1 8 2 3 10) = [] := by rfl
lemma contrib0_cExp3_177 : contrib0 (cExp 3) (S6.mk 4 1 8 2 9 4) = [(S6.mk 0 1 2 2 4 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 2 1 3 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_178 : contrib0 (cExp 3) (S6.mk 4 1 8 8 3 4) = [] := by rfl
lemma contrib0_cExp3_179 : contrib0 (cExp 3) (S6.mk 4 1 10 2 5 6) = [(S6.mk 0 1 4 2 0 6, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 2 0 1 0 5 5, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_180 : contrib0 (cExp 3) (S6.mk 4 1 10 2 11 0) = [(S6.mk 0 1 4 2 6 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 4 1 5 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_181 : contrib0 (cExp 3) (S6.mk 4 1 10 8 5 0) = [(S6.mk 0 1 4 8 0 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_182 : contrib0 (cExp 3) (S6.mk 4 1 12 2 7 2) = [(S6.mk 0 1 6 2 2 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 6 1 1 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 0 3 0 7 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_183 : contrib0 (cExp 3) (S6.mk 4 1 14 2 3 4) = [(S6.mk 2 0 5 0 3 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_184 : contrib0 (cExp 3) (S6.mk 4 1 16 2 5 0) = [(S6.mk 0 1 10 2 0 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_185 : contrib0 (cExp 3) (S6.mk 4 1 18 2 1 2) = [(S6.mk 2 0 9 0 1 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_186 : contrib0 (cExp 3) (S6.mk 4 2 7 0 6 9) = [(S6.mk 0 2 1 0 1 9, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_187 : contrib0 (cExp 3) (S6.mk 4 2 7 0 12 3) = [(S6.mk 0 2 1 0 7 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_188 : contrib0 (cExp 3) (S6.mk 4 2 7 6 6 3) = [(S6.mk 0 0 1 4 5 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 1 6 1 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 1 1 5 0 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 0 1 4 5 3, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_189 : contrib0 (cExp 3) (S6.mk 4 2 9 0 2 11) = [] := by rfl
lemma contrib0_cExp3_190 : contrib0 (cExp 3) (S6.mk 4 2 9 0 8 5) = [(S6.mk 0 2 3 0 3 5, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_191 : contrib0 (cExp 3) (S6.mk 4 2 9 6 2 5) = [(S6.mk 0 0 3 4 1 5, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 0 3 4 1 5, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 2 1 0 4 2 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_192 : contrib0 (cExp 3) (S6.mk 4 2 11 0 4 7) = [] := by rfl
lemma contrib0_cExp3_193 : contrib0 (cExp 3) (S6.mk 4 2 11 0 10 1) = [(S6.mk 0 2 5 0 5 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_194 : contrib0 (cExp 3) (S6.mk 4 2 11 6 4 1) = [(S6.mk 0 0 5 4 3 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 0 5 4 3 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 2 1 2 4 4 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_195 : contrib0 (cExp 3) (S6.mk 4 2 13 0 6 3) = [(S6.mk 0 2 7 0 1 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_196 : contrib0 (cExp 3) (S6.mk 4 2 15 0 2 5) = [] := by rfl
lemma contrib0_cExp3_197 : contrib0 (cExp 3) (S6.mk 4 2 17 0 4 1) = [] := by rfl
lemma contrib0_cExp3_198 : contrib0 (cExp 3) (S6.mk 4 3 6 4 3 8) = [(S6.mk 0 1 0 2 2 8, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 0 2 2 8, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_199 : contrib0 (cExp 3) (S6.mk 4 3 6 4 9 2) = [(S6.mk 0 1 0 2 8 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 3 0 4 4 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 2 0 3 3 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 0 2 8 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_200 : contrib0 (cExp 3) (S6.mk 4 3 6 10 3 2) = [(S6.mk 0 1 0 8 2 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 0 8 2 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_201 : contrib0 (cExp 3) (S6.mk 4 3 8 4 5 4) = [(S6.mk 0 1 2 2 4 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 0 1 4 5 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 3 2 4 0 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 1 2 2 4 4, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_202 : contrib0 (cExp 3) (S6.mk 4 3 10 4 7 0) = [(S6.mk 0 1 4 2 6 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 3 4 4 2 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 2 4 3 1 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 4 2 6 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_203 : contrib0 (cExp 3) (S6.mk 4 3 12 4 3 2) = [(S6.mk 0 1 6 2 2 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 0 5 4 3 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 1 6 2 2 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 2 2 3 2 3 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_204 : contrib0 (cExp 3) (S6.mk 4 4 7 2 2 9) = [(S6.mk 0 2 1 0 1 9, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 0 2 2 8, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 0 1 1 8, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 1 0 1 9, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_205 : contrib0 (cExp 3) (S6.mk 4 4 7 2 8 3) = [(S6.mk 0 2 1 0 7 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 0 2 8 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 0 1 7 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 4 1 2 3 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 3 1 1 2 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 1 0 7 3, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_206 : contrib0 (cExp 3) (S6.mk 4 4 7 8 2 3) = [(S6.mk 0 2 1 6 1 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 0 8 2 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 0 7 1 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 1 6 1 3, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_207 : contrib0 (cExp 3) (S6.mk 4 4 9 2 4 5) = [(S6.mk 0 2 3 0 3 5, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 2 2 4 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 2 1 3 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 3 0 3 5, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 2 3 0 0 4 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_208 : contrib0 (cExp 3) (S6.mk 4 4 11 2 6 1) = [(S6.mk 0 2 5 0 5 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 4 2 6 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 4 1 5 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 4 5 2 1 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 3 5 1 0 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 5 0 5 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 2 3 2 0 6 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_209 : contrib0 (cExp 3) (S6.mk 4 4 13 2 2 3) = [(S6.mk 0 2 7 0 1 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 6 2 2 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 6 1 1 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 7 0 1 3, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 2 3 4 0 2 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_210 : contrib0 (cExp 3) (S6.mk 4 5 6 0 5 8) = [(S6.mk 0 5 0 0 0 8, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_211 : contrib0 (cExp 3) (S6.mk 4 5 6 0 11 2) = [(S6.mk 0 5 0 0 6 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_212 : contrib0 (cExp 3) (S6.mk 4 5 6 6 5 2) = [(S6.mk 0 3 0 4 4 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 5 0 6 0 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 3 0 4 4 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_213 : contrib0 (cExp 3) (S6.mk 4 5 8 0 1 10) = [(S6.mk 0 2 1 0 1 9, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_214 : contrib0 (cExp 3) (S6.mk 4 5 8 0 7 4) = [(S6.mk 0 2 1 0 7 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 5 2 0 2 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_215 : contrib0 (cExp 3) (S6.mk 4 5 8 6 1 4) = [(S6.mk 0 3 2 4 0 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 1 6 1 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 1 1 5 0 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 3 2 4 0 4, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_216 : contrib0 (cExp 3) (S6.mk 4 5 10 0 3 6) = [(S6.mk 0 2 3 0 3 5, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_217 : contrib0 (cExp 3) (S6.mk 4 5 10 0 9 0) = [(S6.mk 0 5 4 0 4 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_218 : contrib0 (cExp 3) (S6.mk 4 5 10 6 3 0) = [(S6.mk 0 3 4 4 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 3 4 4 2 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_219 : contrib0 (cExp 3) (S6.mk 4 5 12 0 5 2) = [(S6.mk 0 2 5 0 5 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 5 6 0 0 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_220 : contrib0 (cExp 3) (S6.mk 4 5 14 0 1 4) = [(S6.mk 0 2 7 0 1 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_221 : contrib0 (cExp 3) (S6.mk 4 5 16 0 3 0) = [] := by rfl
lemma contrib0_cExp3_222 : contrib0 (cExp 3) (S6.mk 4 6 7 4 4 3) = [(S6.mk 0 4 1 2 3 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 3 0 4 4 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 2 0 3 3 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 4 1 2 3 3, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_223 : contrib0 (cExp 3) (S6.mk 4 6 9 4 0 5) = [(S6.mk 0 3 2 4 0 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 2 5 0 2 0 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_224 : contrib0 (cExp 3) (S6.mk 4 6 11 4 2 1) = [(S6.mk 0 4 5 2 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 3 4 4 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 2 4 3 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 4 5 2 1 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 2 5 2 2 2 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_225 : contrib0 (cExp 3) (S6.mk 4 7 6 2 1 8) = [(S6.mk 0 5 0 0 0 8, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 5 0 0 0 8, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_226 : contrib0 (cExp 3) (S6.mk 4 7 6 2 7 2) = [(S6.mk 0 5 0 0 6 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 7 0 2 2 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 6 0 1 1 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 5 0 0 6 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_227 : contrib0 (cExp 3) (S6.mk 4 7 6 8 1 2) = [(S6.mk 0 5 0 6 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 5 0 6 0 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_228 : contrib0 (cExp 3) (S6.mk 4 7 8 2 3 4) = [(S6.mk 0 5 2 0 2 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 4 1 2 3 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 3 1 1 2 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 5 2 0 2 4, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_229 : contrib0 (cExp 3) (S6.mk 4 7 10 2 5 0) = [(S6.mk 0 5 4 0 4 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 7 4 2 0 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 5 4 0 4 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_230 : contrib0 (cExp 3) (S6.mk 4 7 12 2 1 2) = [(S6.mk 0 5 6 0 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 4 5 2 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 3 5 1 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 5 6 0 0 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 2 6 3 0 1 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_231 : contrib0 (cExp 3) (S6.mk 4 8 7 0 6 3) = [(S6.mk 0 5 0 0 6 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 8 1 0 1 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_232 : contrib0 (cExp 3) (S6.mk 4 8 7 6 0 3) = [(S6.mk 0 5 0 6 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_233 : contrib0 (cExp 3) (S6.mk 4 8 9 0 2 5) = [(S6.mk 0 5 2 0 2 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_234 : contrib0 (cExp 3) (S6.mk 4 8 11 0 4 1) = [(S6.mk 0 5 4 0 4 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_235 : contrib0 (cExp 3) (S6.mk 4 8 13 0 0 3) = [(S6.mk 0 5 6 0 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_236 : contrib0 (cExp 3) (S6.mk 4 9 6 4 3 2) = [(S6.mk 0 7 0 2 2 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 7 0 2 2 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_237 : contrib0 (cExp 3) (S6.mk 4 9 10 4 1 0) = [(S6.mk 0 7 4 2 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 7 4 2 0 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_238 : contrib0 (cExp 3) (S6.mk 4 10 7 2 2 3) = [(S6.mk 0 8 1 0 1 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 7 0 2 2 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 6 0 1 1 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 8 1 0 1 3, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_239 : contrib0 (cExp 3) (S6.mk 4 10 11 2 0 1) = [(S6.mk 0 7 4 2 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 2 9 2 0 0 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_240 : contrib0 (cExp 3) (S6.mk 4 11 6 0 5 2) = [(S6.mk 0 11 0 0 0 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_241 : contrib0 (cExp 3) (S6.mk 4 11 8 0 1 4) = [(S6.mk 0 8 1 0 1 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_242 : contrib0 (cExp 3) (S6.mk 4 11 10 0 3 0) = [] := by rfl
lemma contrib0_cExp3_243 : contrib0 (cExp 3) (S6.mk 4 13 6 2 1 2) = [(S6.mk 0 11 0 0 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 11 0 0 0 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_244 : contrib0 (cExp 3) (S6.mk 4 14 7 0 0 3) = [(S6.mk 0 11 0 0 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_245 : contrib0 (cExp 3) (S6.mk 5 0 10 5 4 4) = [] := by rfl
lemma contrib0_cExp3_246 : contrib0 (cExp 3) (S6.mk 5 0 12 5 0 6) = [] := by rfl
lemma contrib0_cExp3_247 : contrib0 (cExp 3) (S6.mk 5 0 14 5 2 2) = [] := by rfl
lemma contrib0_cExp3_248 : contrib0 (cExp 3) (S6.mk 5 1 7 3 5 7) = [(S6.mk 1 1 1 3 0 7, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_249 : contrib0 (cExp 3) (S6.mk 5 1 7 3 11 1) = [(S6.mk 1 1 1 3 6 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 0 1 2 5 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_250 : contrib0 (cExp 3) (S6.mk 5 1 7 9 5 1) = [(S6.mk 1 1 1 9 0 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_251 : contrib0 (cExp 3) (S6.mk 5 1 9 3 1 9) = [(S6.mk 3 0 0 1 1 8, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_252 : contrib0 (cExp 3) (S6.mk 5 1 9 3 7 3) = [(S6.mk 1 1 3 3 2 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 0 3 2 1 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 3 0 0 1 7 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_253 : contrib0 (cExp 3) (S6.mk 5 1 9 9 1 3) = [(S6.mk 3 0 0 7 1 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_254 : contrib0 (cExp 3) (S6.mk 5 1 11 3 3 5) = [(S6.mk 3 0 2 1 3 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_255 : contrib0 (cExp 3) (S6.mk 5 1 13 3 5 1) = [(S6.mk 1 1 7 3 0 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 4 1 5 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_256 : contrib0 (cExp 3) (S6.mk 5 1 15 3 1 3) = [(S6.mk 3 0 6 1 1 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_257 : contrib0 (cExp 3) (S6.mk 5 2 6 7 2 6) = [(S6.mk 1 0 0 5 1 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 0 0 5 1 6, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_258 : contrib0 (cExp 3) (S6.mk 5 2 6 13 2 0) = [(S6.mk 1 0 0 11 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 0 0 11 1 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_259 : contrib0 (cExp 3) (S6.mk 5 2 8 1 4 8) = [] := by rfl
lemma contrib0_cExp3_260 : contrib0 (cExp 3) (S6.mk 5 2 8 1 10 2) = [(S6.mk 1 2 2 1 5 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 2 0 4 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_261 : contrib0 (cExp 3) (S6.mk 5 2 8 7 4 2) = [(S6.mk 1 0 2 5 3 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 0 2 5 3 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_262 : contrib0 (cExp 3) (S6.mk 5 2 10 1 0 10) = [] := by rfl
lemma contrib0_cExp3_263 : contrib0 (cExp 3) (S6.mk 5 2 10 1 6 4) = [(S6.mk 1 2 4 1 1 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 4 0 0 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_264 : contrib0 (cExp 3) (S6.mk 5 2 10 7 0 4) = [(S6.mk 3 1 1 5 0 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_265 : contrib0 (cExp 3) (S6.mk 5 2 12 1 2 6) = [] := by rfl
lemma contrib0_cExp3_266 : contrib0 (cExp 3) (S6.mk 5 2 12 7 2 0) = [(S6.mk 1 0 6 5 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 0 6 5 1 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_267 : contrib0 (cExp 3) (S6.mk 5 2 14 1 4 2) = [] := by rfl
lemma contrib0_cExp3_268 : contrib0 (cExp 3) (S6.mk 5 2 16 1 0 4) = [] := by rfl
lemma contrib0_cExp3_269 : contrib0 (cExp 3) (S6.mk 5 3 7 5 1 7) = [(S6.mk 1 1 1 3 0 7, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 0 0 5 1 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 1 1 3 0 7, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_270 : contrib0 (cExp 3) (S6.mk 5 3 7 5 7 1) = [(S6.mk 1 1 1 3 6 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 0 0 5 7 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 3 1 5 2 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 2 1 4 1 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 1 1 3 6 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_271 : contrib0 (cExp 3) (S6.mk 5 3 7 11 1 1) = [(S6.mk 1 1 1 9 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 0 0 11 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 1 1 9 0 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_272 : contrib0 (cExp 3) (S6.mk 5 3 9 5 3 3) = [(S6.mk 1 1 3 3 2 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 0 2 5 3 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 1 3 3 2 3, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 3 2 0 3 3 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_273 : contrib0 (cExp 3) (S6.mk 5 3 13 5 1 1) = [(S6.mk 1 1 7 3 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 0 6 5 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 1 7 3 0 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 3 2 4 3 1 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_274 : contrib0 (cExp 3) (S6.mk 5 4 6 3 4 6) = [(S6.mk 1 2 0 1 3 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 0 1 3 6, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_275 : contrib0 (cExp 3) (S6.mk 5 4 6 3 10 0) = [(S6.mk 1 2 0 1 9 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 4 0 3 5 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 3 0 2 4 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 0 1 9 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_276 : contrib0 (cExp 3) (S6.mk 5 4 6 9 4 0) = [(S6.mk 1 2 0 7 3 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 0 7 3 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_277 : contrib0 (cExp 3) (S6.mk 5 4 8 3 6 2) = [(S6.mk 1 2 2 1 5 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 1 1 3 6 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 0 1 2 5 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 4 2 3 1 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 3 2 2 0 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 2 1 5 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_278 : contrib0 (cExp 3) (S6.mk 5 4 10 3 2 4) = [(S6.mk 1 2 4 1 1 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 1 3 3 2 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 0 3 2 1 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 4 1 1 4, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 3 3 1 1 2 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_279 : contrib0 (cExp 3) (S6.mk 5 4 12 3 4 0) = [(S6.mk 1 2 6 1 3 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 6 1 3 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_280 : contrib0 (cExp 3) (S6.mk 5 4 14 3 0 2) = [(S6.mk 1 1 7 3 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 3 5 1 0 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_281 : contrib0 (cExp 3) (S6.mk 5 5 7 1 3 7) = [(S6.mk 1 2 0 1 3 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 0 0 2 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_282 : contrib0 (cExp 3) (S6.mk 5 5 7 1 9 1) = [(S6.mk 1 2 0 1 9 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 0 0 8 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 5 1 1 4 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 4 1 0 3 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_283 : contrib0 (cExp 3) (S6.mk 5 5 7 7 3 1) = [(S6.mk 1 3 1 5 2 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 0 7 3 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 0 6 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 3 1 5 2 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_284 : contrib0 (cExp 3) (S6.mk 5 5 9 1 5 3) = [(S6.mk 1 2 2 1 5 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 2 0 4 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 5 3 1 0 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_285 : contrib0 (cExp 3) (S6.mk 5 5 11 1 1 5) = [(S6.mk 1 2 4 1 1 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 4 0 0 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_286 : contrib0 (cExp 3) (S6.mk 5 5 13 1 3 1) = [(S6.mk 1 2 6 1 3 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 6 0 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_287 : contrib0 (cExp 3) (S6.mk 5 6 6 5 0 6) = [] := by rfl
lemma contrib0_cExp3_288 : contrib0 (cExp 3) (S6.mk 5 6 6 5 6 0) = [(S6.mk 1 4 0 3 5 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 6 0 5 1 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 5 0 4 0 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 4 0 3 5 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_289 : contrib0 (cExp 3) (S6.mk 5 6 8 5 2 2) = [(S6.mk 1 4 2 3 1 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 3 1 5 2 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 2 1 4 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 4 2 3 1 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_290 : contrib0 (cExp 3) (S6.mk 5 6 12 5 0 0) = [] := by rfl
lemma contrib0_cExp3_291 : contrib0 (cExp 3) (S6.mk 5 7 7 3 5 1) = [(S6.mk 1 5 1 1 4 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 4 0 3 5 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 3 0 2 4 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 7 1 3 0 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 5 1 1 4 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_292 : contrib0 (cExp 3) (S6.mk 5 7 9 3 1 3) = [(S6.mk 1 5 3 1 0 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 4 2 3 1 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 3 2 2 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 5 3 1 0 3, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 3 6 0 1 1 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_293 : contrib0 (cExp 3) (S6.mk 5 8 6 1 2 6) = [] := by rfl
lemma contrib0_cExp3_294 : contrib0 (cExp 3) (S6.mk 5 8 6 1 8 0) = [(S6.mk 1 8 0 1 3 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 7 0 0 2 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_295 : contrib0 (cExp 3) (S6.mk 5 8 6 7 2 0) = [(S6.mk 1 6 0 5 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 6 0 5 1 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_296 : contrib0 (cExp 3) (S6.mk 5 8 8 1 4 2) = [(S6.mk 1 5 1 1 4 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 4 1 0 3 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_297 : contrib0 (cExp 3) (S6.mk 5 8 12 1 2 0) = [] := by rfl
lemma contrib0_cExp3_298 : contrib0 (cExp 3) (S6.mk 5 9 7 5 1 1) = [(S6.mk 1 7 1 3 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 6 0 5 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 5 0 4 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 7 1 3 0 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_299 : contrib0 (cExp 3) (S6.mk 5 10 6 3 4 0) = [(S6.mk 1 8 0 1 3 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 8 0 1 3 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_300 : contrib0 (cExp 3) (S6.mk 5 10 8 3 0 2) = [(S6.mk 1 7 1 3 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_301 : contrib0 (cExp 3) (S6.mk 5 11 7 1 3 1) = [(S6.mk 1 8 0 1 3 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 7 0 0 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_302 : contrib0 (cExp 3) (S6.mk 5 14 6 1 2 0) = [] := by rfl
lemma contrib0_cExp3_303 : contrib0 (cExp 3) (S6.mk 6 0 7 0 4 11) = [] := by rfl
lemma contrib0_cExp3_304 : contrib0 (cExp 3) (S6.mk 6 0 7 0 10 5) = [(S6.mk 2 0 1 0 5 5, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_305 : contrib0 (cExp 3) (S6.mk 6 0 7 6 4 5) = [] := by rfl
lemma contrib0_cExp3_306 : contrib0 (cExp 3) (S6.mk 6 0 9 0 0 13) = [] := by rfl
lemma contrib0_cExp3_307 : contrib0 (cExp 3) (S6.mk 6 0 9 0 6 7) = [(S6.mk 2 0 3 0 1 7, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_308 : contrib0 (cExp 3) (S6.mk 6 0 9 0 12 1) = [(S6.mk 2 0 3 0 7 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_309 : contrib0 (cExp 3) (S6.mk 6 0 9 6 0 7) = [] := by rfl
lemma contrib0_cExp3_310 : contrib0 (cExp 3) (S6.mk 6 0 9 6 6 1) = [(S6.mk 2 0 3 6 1 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_311 : contrib0 (cExp 3) (S6.mk 6 0 9 12 0 1) = [] := by rfl
lemma contrib0_cExp3_312 : contrib0 (cExp 3) (S6.mk 6 0 11 0 2 9) = [] := by rfl
lemma contrib0_cExp3_313 : contrib0 (cExp 3) (S6.mk 6 0 11 0 8 3) = [(S6.mk 2 0 5 0 3 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_314 : contrib0 (cExp 3) (S6.mk 6 0 11 6 2 3) = [] := by rfl
lemma contrib0_cExp3_315 : contrib0 (cExp 3) (S6.mk 6 0 13 0 4 5) = [] := by rfl
lemma contrib0_cExp3_316 : contrib0 (cExp 3) (S6.mk 6 0 15 0 0 7) = [] := by rfl
lemma contrib0_cExp3_317 : contrib0 (cExp 3) (S6.mk 6 0 15 0 6 1) = [(S6.mk 2 0 9 0 1 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_318 : contrib0 (cExp 3) (S6.mk 6 0 15 6 0 1) = [] := by rfl
lemma contrib0_cExp3_319 : contrib0 (cExp 3) (S6.mk 6 0 17 0 2 3) = [] := by rfl
lemma contrib0_cExp3_320 : contrib0 (cExp 3) (S6.mk 6 0 21 0 0 1) = [] := by rfl
lemma contrib0_cExp3_321 : contrib0 (cExp 3) (S6.mk 6 1 6 4 7 4) = [(S6.mk 2 1 0 4 2 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 0 0 3 1 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_322 : contrib0 (cExp 3) (S6.mk 6 1 8 4 3 6) = [] := by rfl
lemma contrib0_cExp3_323 : contrib0 (cExp 3) (S6.mk 6 1 8 4 9 0) = [(S6.mk 2 1 2 4 4 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 0 2 3 3 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp3_324 : contrib0 (cExp 3) (S6.mk 6 1 8 10 3 0) = [] := by rfl
lemma contrib0_cExp3_325 : contrib0 (cExp 3) (S6.mk 6 1 10 4 5 2) = [(S6.mk 2 1 4 4 0 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 0 1 2 5 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_326 : contrib0 (cExp 3) (S6.mk 6 1 12 4 1 4) = [(S6.mk 4 0 3 2 1 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_327 : contrib0 (cExp 3) (S6.mk 6 1 14 4 3 0) = [] := by rfl
lemma contrib0_cExp3_328 : contrib0 (cExp 3) (S6.mk 6 2 9 2 2 7) = [(S6.mk 2 0 3 0 1 7, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 0 3 0 1 7, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 4 1 0 0 2 6, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_329 : contrib0 (cExp 3) (S6.mk 6 2 9 2 8 1) = [(S6.mk 2 0 3 0 7 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 2 3 2 3 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 1 3 1 2 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 0 3 0 7 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 4 1 0 0 8 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_330 : contrib0 (cExp 3) (S6.mk 6 2 9 8 2 1) = [(S6.mk 2 0 3 6 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 0 3 6 1 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 4 1 0 6 2 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_331 : contrib0 (cExp 3) (S6.mk 6 2 15 2 2 1) = [(S6.mk 2 0 9 0 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 0 9 0 1 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 4 1 6 0 2 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_332 : contrib0 (cExp 3) (S6.mk 6 3 10 0 1 8) = [(S6.mk 2 0 3 0 1 7, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_333 : contrib0 (cExp 3) (S6.mk 6 3 10 6 1 2) = [(S6.mk 2 1 4 4 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 0 3 6 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 2 1 4 4 0 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 4 2 1 4 1 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_334 : contrib0 (cExp 3) (S6.mk 6 3 16 0 1 2) = [(S6.mk 2 0 9 0 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_335 : contrib0 (cExp 3) (S6.mk 6 4 11 4 0 3) = [(S6.mk 2 1 4 4 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 3 2 2 0 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_336 : contrib0 (cExp 3) (S6.mk 6 5 8 2 1 6) = [(S6.mk 2 3 2 0 0 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 2 1 2 1 5, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 1 1 1 0 5, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 3 2 0 0 6, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_337 : contrib0 (cExp 3) (S6.mk 6 5 8 8 1 0) = [(S6.mk 2 3 2 6 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 3 2 6 0 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_338 : contrib0 (cExp 3) (S6.mk 6 5 14 2 1 0) = [(S6.mk 2 3 8 0 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 3 8 0 0 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_339 : contrib0 (cExp 3) (S6.mk 6 6 9 0 0 7) = [(S6.mk 2 3 2 0 0 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_340 : contrib0 (cExp 3) (S6.mk 6 6 9 6 0 1) = [(S6.mk 2 3 2 6 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 5 0 4 0 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_341 : contrib0 (cExp 3) (S6.mk 6 8 9 2 2 1) = [(S6.mk 2 6 3 0 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 5 2 2 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 4 2 1 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 6 3 0 1 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 4 7 0 0 2 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_342 : contrib0 (cExp 3) (S6.mk 7 0 6 1 6 8) = [(S6.mk 3 0 0 1 1 8, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_343 : contrib0 (cExp 3) (S6.mk 7 0 6 1 12 2) = [(S6.mk 3 0 0 1 7 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_344 : contrib0 (cExp 3) (S6.mk 7 0 6 7 6 2) = [(S6.mk 3 0 0 7 1 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_345 : contrib0 (cExp 3) (S6.mk 7 0 8 1 2 10) = [] := by rfl
lemma contrib0_cExp3_346 : contrib0 (cExp 3) (S6.mk 7 0 8 1 8 4) = [(S6.mk 3 0 2 1 3 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_347 : contrib0 (cExp 3) (S6.mk 7 0 8 7 2 4) = [] := by rfl
lemma contrib0_cExp3_348 : contrib0 (cExp 3) (S6.mk 7 0 10 1 4 6) = [] := by rfl
lemma contrib0_cExp3_349 : contrib0 (cExp 3) (S6.mk 7 0 10 1 10 0) = [(S6.mk 3 0 4 1 5 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_350 : contrib0 (cExp 3) (S6.mk 7 0 10 7 4 0) = [] := by rfl
lemma contrib0_cExp3_351 : contrib0 (cExp 3) (S6.mk 7 0 12 1 0 8) = [] := by rfl
lemma contrib0_cExp3_352 : contrib0 (cExp 3) (S6.mk 7 0 12 1 6 2) = [(S6.mk 3 0 6 1 1 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_353 : contrib0 (cExp 3) (S6.mk 7 0 12 7 0 2) = [] := by rfl
lemma contrib0_cExp3_354 : contrib0 (cExp 3) (S6.mk 7 0 14 1 2 4) = [] := by rfl
lemma contrib0_cExp3_355 : contrib0 (cExp 3) (S6.mk 7 0 16 1 4 0) = [] := by rfl
lemma contrib0_cExp3_356 : contrib0 (cExp 3) (S6.mk 7 1 9 5 1 5) = [(S6.mk 0 0 3 4 1 5, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 0 3 4 1 5, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 5 0 0 3 1 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_357 : contrib0 (cExp 3) (S6.mk 7 1 11 5 3 1) = [(S6.mk 0 0 5 4 3 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 0 5 4 3 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 5 0 2 3 3 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_358 : contrib0 (cExp 3) (S6.mk 7 2 6 3 2 8) = [(S6.mk 0 1 0 2 2 8, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 0 1 1 8, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 0 2 2 8, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 3 0 0 1 1 8, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_359 : contrib0 (cExp 3) (S6.mk 7 2 6 3 8 2) = [(S6.mk 0 1 0 2 8 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 0 1 7 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 3 2 0 3 3 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 1 0 2 2 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 0 2 8 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 3 0 0 1 7 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_360 : contrib0 (cExp 3) (S6.mk 7 2 6 9 2 2) = [(S6.mk 0 1 0 8 2 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 0 7 1 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 0 8 2 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 3 0 0 7 1 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_361 : contrib0 (cExp 3) (S6.mk 7 2 8 3 4 4) = [(S6.mk 0 1 2 2 4 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 2 1 3 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 2 2 4 4, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 3 0 2 1 3 4, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_362 : contrib0 (cExp 3) (S6.mk 7 2 10 3 6 0) = [(S6.mk 0 1 4 2 6 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 4 1 5 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 3 2 4 3 1 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 1 4 2 0 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 4 2 6 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 3 0 4 1 5 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_363 : contrib0 (cExp 3) (S6.mk 7 2 12 3 2 2) = [(S6.mk 0 1 6 2 2 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 6 1 1 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 6 2 2 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 3 0 6 1 1 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 5 1 3 1 2 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_364 : contrib0 (cExp 3) (S6.mk 7 3 7 1 1 9) = [(S6.mk 0 2 1 0 1 9, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 0 1 1 8, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 2 1 0 1 9, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_365 : contrib0 (cExp 3) (S6.mk 7 3 9 1 3 5) = [(S6.mk 0 2 3 0 3 5, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 2 1 3 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 2 3 0 3 5, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_366 : contrib0 (cExp 3) (S6.mk 7 3 11 1 5 1) = [(S6.mk 0 2 5 0 5 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 4 1 5 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 3 5 1 0 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 2 5 0 5 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_367 : contrib0 (cExp 3) (S6.mk 7 3 13 1 1 3) = [(S6.mk 0 2 7 0 1 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 6 1 1 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 2 7 0 1 3, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_368 : contrib0 (cExp 3) (S6.mk 7 4 6 5 4 2) = [(S6.mk 0 3 0 4 4 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 2 0 3 3 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 3 0 4 4 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 3 2 0 3 3 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_369 : contrib0 (cExp 3) (S6.mk 7 4 10 5 2 0) = [(S6.mk 0 3 4 4 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 2 4 3 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 3 4 4 2 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 3 2 4 3 1 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_370 : contrib0 (cExp 3) (S6.mk 7 5 11 3 1 1) = [(S6.mk 0 4 5 2 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 3 5 1 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 3 2 4 3 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 1 4 2 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 4 5 2 1 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 3 3 5 1 0 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 5 4 2 1 1 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_371 : contrib0 (cExp 3) (S6.mk 7 6 6 1 6 2) = [(S6.mk 0 5 0 0 6 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 6 0 1 1 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 5 0 0 0 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 5 0 0 6 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_372 : contrib0 (cExp 3) (S6.mk 7 6 8 1 2 4) = [(S6.mk 0 5 2 0 2 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 3 1 1 2 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 2 1 0 1 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 5 2 0 2 4, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_373 : contrib0 (cExp 3) (S6.mk 8 0 7 2 4 7) = [] := by rfl
lemma contrib0_cExp3_374 : contrib0 (cExp 3) (S6.mk 8 0 7 2 10 1) = [(S6.mk 4 0 1 2 5 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_375 : contrib0 (cExp 3) (S6.mk 8 0 7 8 4 1) = [] := by rfl
lemma contrib0_cExp3_376 : contrib0 (cExp 3) (S6.mk 8 1 6 6 1 6) = [(S6.mk 1 0 0 5 1 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 0 0 5 1 6, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_377 : contrib0 (cExp 3) (S6.mk 8 1 6 6 7 0) = [(S6.mk 1 0 0 5 7 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 0 6 2 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 0 0 5 1 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 0 0 5 7 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_378 : contrib0 (cExp 3) (S6.mk 8 1 6 12 1 0) = [(S6.mk 1 0 0 11 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 0 0 11 1 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_379 : contrib0 (cExp 3) (S6.mk 8 1 8 6 3 2) = [(S6.mk 1 0 2 5 3 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 0 2 5 3 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_380 : contrib0 (cExp 3) (S6.mk 8 1 12 6 1 0) = [(S6.mk 1 0 6 5 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 0 6 5 1 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_381 : contrib0 (cExp 3) (S6.mk 8 3 6 2 3 6) = [(S6.mk 1 2 0 1 3 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 0 0 2 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 0 1 3 6, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 4 1 0 0 2 6, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_382 : contrib0 (cExp 3) (S6.mk 8 3 6 2 9 0) = [(S6.mk 1 2 0 1 9 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 0 0 8 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 4 3 0 2 4 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 2 0 1 3 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 0 1 9 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 4 1 0 0 8 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_383 : contrib0 (cExp 3) (S6.mk 8 3 6 8 3 0) = [(S6.mk 1 2 0 7 3 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 0 6 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 0 7 3 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 4 1 0 6 2 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_384 : contrib0 (cExp 3) (S6.mk 8 5 6 4 5 0) = [(S6.mk 1 4 0 3 5 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 3 0 2 4 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 4 5 0 4 0 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 4 0 3 5 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 4 3 0 2 4 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_385 : contrib0 (cExp 3) (S6.mk 8 5 8 4 1 2) = [(S6.mk 1 4 2 3 1 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 3 2 2 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 4 2 1 4 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 1 1 3 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 4 2 3 1 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 4 3 2 2 0 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_386 : contrib0 (cExp 3) (S6.mk 10 0 7 4 4 3) = [] := by rfl
lemma contrib0_cExp3_387 : contrib0 (cExp 3) (S6.mk 10 0 9 4 0 5) = [] := by rfl
lemma contrib0_cExp3_388 : contrib0 (cExp 3) (S6.mk 10 0 11 4 2 1) = [] := by rfl
lemma contrib0_cExp3_389 : contrib0 (cExp 3) (S6.mk 10 1 6 2 1 8) = [(S6.mk 3 0 0 1 1 8, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 0 1 1 8, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_390 : contrib0 (cExp 3) (S6.mk 10 1 6 2 7 2) = [(S6.mk 3 0 0 1 7 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 1 0 2 2 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 9 0 0 1 1 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 3 0 0 1 7 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_391 : contrib0 (cExp 3) (S6.mk 10 1 6 8 1 2) = [(S6.mk 3 0 0 7 1 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 0 7 1 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_392 : contrib0 (cExp 3) (S6.mk 10 1 8 2 3 4) = [(S6.mk 3 0 2 1 3 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 2 1 3 4, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_393 : contrib0 (cExp 3) (S6.mk 10 1 10 2 5 0) = [(S6.mk 3 0 4 1 5 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 1 4 2 0 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 4 1 5 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_394 : contrib0 (cExp 3) (S6.mk 10 1 12 2 1 2) = [(S6.mk 3 0 6 1 1 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 6 1 1 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 8 0 3 0 1 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_395 : contrib0 (cExp 3) (S6.mk 10 2 7 0 0 9) = [] := by rfl
lemma contrib0_cExp3_396 : contrib0 (cExp 3) (S6.mk 10 2 7 0 6 3) = [(S6.mk 6 2 1 0 1 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_397 : contrib0 (cExp 3) (S6.mk 10 2 7 6 0 3) = [(S6.mk 3 1 1 5 0 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 1 1 5 0 3, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_398 : contrib0 (cExp 3) (S6.mk 10 2 9 0 2 5) = [] := by rfl
lemma contrib0_cExp3_399 : contrib0 (cExp 3) (S6.mk 10 2 11 0 4 1) = [] := by rfl
lemma contrib0_cExp3_400 : contrib0 (cExp 3) (S6.mk 10 3 6 4 3 2) = [(S6.mk 3 2 0 3 3 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 1 0 2 2 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 3 2 0 3 3 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 6 1 0 2 2 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_401 : contrib0 (cExp 3) (S6.mk 10 3 10 4 1 0) = [(S6.mk 3 2 4 3 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 1 4 2 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 3 2 4 3 1 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 6 1 4 2 0 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_402 : contrib0 (cExp 3) (S6.mk 10 4 7 2 2 3) = [(S6.mk 3 3 1 1 2 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 2 1 0 1 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 6 1 0 2 2 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 9 0 0 1 1 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 3 3 1 1 2 3, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 6 2 1 0 1 3, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_403 : contrib0 (cExp 3) (S6.mk 10 4 11 2 0 1) = [(S6.mk 3 3 5 1 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 1 4 2 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 3 5 1 0 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 8 3 2 0 0 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_404 : contrib0 (cExp 3) (S6.mk 10 5 6 0 5 2) = [(S6.mk 6 5 0 0 0 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_405 : contrib0 (cExp 3) (S6.mk 10 5 8 0 1 4) = [(S6.mk 6 2 1 0 1 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_406 : contrib0 (cExp 3) (S6.mk 10 5 10 0 3 0) = [] := by rfl
lemma contrib0_cExp3_407 : contrib0 (cExp 3) (S6.mk 10 7 6 2 1 2) = [(S6.mk 3 6 0 1 1 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 5 0 0 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 3 6 0 1 1 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 6 5 0 0 0 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_408 : contrib0 (cExp 3) (S6.mk 10 8 7 0 0 3) = [(S6.mk 6 5 0 0 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_409 : contrib0 (cExp 3) (S6.mk 11 0 6 5 0 6) = [] := by rfl
lemma contrib0_cExp3_410 : contrib0 (cExp 3) (S6.mk 11 0 6 5 6 0) = [(S6.mk 7 0 0 5 1 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_411 : contrib0 (cExp 3) (S6.mk 11 0 6 11 0 0) = [] := by rfl
lemma contrib0_cExp3_412 : contrib0 (cExp 3) (S6.mk 11 1 7 3 5 1) = [(S6.mk 4 0 1 2 5 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 1 1 3 0 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 0 1 2 5 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_413 : contrib0 (cExp 3) (S6.mk 11 1 9 3 1 3) = [(S6.mk 4 0 3 2 1 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 0 3 2 1 3, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 9 0 0 1 1 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_414 : contrib0 (cExp 3) (S6.mk 11 2 6 1 2 6) = [(S6.mk 4 1 0 0 2 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 0 0 2 6, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_415 : contrib0 (cExp 3) (S6.mk 11 2 6 1 8 0) = [(S6.mk 4 1 0 0 8 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 2 0 1 3 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 10 1 0 0 2 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 4 1 0 0 8 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_416 : contrib0 (cExp 3) (S6.mk 11 2 6 7 2 0) = [(S6.mk 4 1 0 6 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 0 0 5 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 4 1 0 6 2 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 7 0 0 5 1 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_417 : contrib0 (cExp 3) (S6.mk 11 2 8 1 4 2) = [(S6.mk 4 1 2 0 4 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 2 0 4 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_418 : contrib0 (cExp 3) (S6.mk 11 2 10 1 0 4) = [(S6.mk 4 1 4 0 0 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 4 0 0 4, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_419 : contrib0 (cExp 3) (S6.mk 11 2 12 1 2 0) = [(S6.mk 4 1 6 0 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 6 0 2 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_420 : contrib0 (cExp 3) (S6.mk 11 3 7 5 1 1) = [(S6.mk 4 2 1 4 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 1 1 3 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 7 0 0 5 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 2 1 4 1 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 7 1 1 3 0 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_421 : contrib0 (cExp 3) (S6.mk 11 4 8 3 0 2) = [(S6.mk 4 3 2 2 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 1 1 3 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 3 2 2 0 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_422 : contrib0 (cExp 3) (S6.mk 11 5 7 1 3 1) = [(S6.mk 4 4 1 0 3 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 2 0 1 3 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 10 1 0 0 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 4 4 1 0 3 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_423 : contrib0 (cExp 3) (S6.mk 11 6 6 5 0 0) = [(S6.mk 4 5 0 4 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 5 0 4 0 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_424 : contrib0 (cExp 3) (S6.mk 11 8 6 1 2 0) = [(S6.mk 4 7 0 0 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 7 0 0 2 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_425 : contrib0 (cExp 3) (S6.mk 12 0 1 0 4 11) = [] := by rfl
lemma contrib0_cExp3_426 : contrib0 (cExp 3) (S6.mk 12 0 1 0 10 5) = [] := by rfl
lemma contrib0_cExp3_427 : contrib0 (cExp 3) (S6.mk 12 0 1 6 4 5) = [] := by rfl
lemma contrib0_cExp3_428 : contrib0 (cExp 3) (S6.mk 12 0 3 0 0 13) = [] := by rfl
lemma contrib0_cExp3_429 : contrib0 (cExp 3) (S6.mk 12 0 3 0 6 7) = [] := by rfl
lemma contrib0_cExp3_430 : contrib0 (cExp 3) (S6.mk 12 0 3 0 12 1) = [] := by rfl
lemma contrib0_cExp3_431 : contrib0 (cExp 3) (S6.mk 12 0 3 6 0 7) = [] := by rfl
lemma contrib0_cExp3_432 : contrib0 (cExp 3) (S6.mk 12 0 3 6 6 1) = [] := by rfl
lemma contrib0_cExp3_433 : contrib0 (cExp 3) (S6.mk 12 0 3 12 0 1) = [] := by rfl
lemma contrib0_cExp3_434 : contrib0 (cExp 3) (S6.mk 12 0 5 0 2 9) = [] := by rfl
lemma contrib0_cExp3_435 : contrib0 (cExp 3) (S6.mk 12 0 5 0 8 3) = [] := by rfl
lemma contrib0_cExp3_436 : contrib0 (cExp 3) (S6.mk 12 0 5 6 2 3) = [] := by rfl
lemma contrib0_cExp3_437 : contrib0 (cExp 3) (S6.mk 12 0 7 0 4 5) = [] := by rfl
lemma contrib0_cExp3_438 : contrib0 (cExp 3) (S6.mk 12 0 9 0 0 7) = [] := by rfl
lemma contrib0_cExp3_439 : contrib0 (cExp 3) (S6.mk 12 0 9 0 6 1) = [(S6.mk 8 0 3 0 1 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_440 : contrib0 (cExp 3) (S6.mk 12 0 9 6 0 1) = [] := by rfl
lemma contrib0_cExp3_441 : contrib0 (cExp 3) (S6.mk 12 0 11 0 2 3) = [] := by rfl
lemma contrib0_cExp3_442 : contrib0 (cExp 3) (S6.mk 12 0 15 0 0 1) = [] := by rfl
lemma contrib0_cExp3_443 : contrib0 (cExp 3) (S6.mk 12 1 0 4 1 10) = [] := by rfl
lemma contrib0_cExp3_444 : contrib0 (cExp 3) (S6.mk 12 1 0 4 7 4) = [] := by rfl
lemma contrib0_cExp3_445 : contrib0 (cExp 3) (S6.mk 12 1 2 4 3 6) = [] := by rfl
lemma contrib0_cExp3_446 : contrib0 (cExp 3) (S6.mk 12 1 2 4 9 0) = [] := by rfl
lemma contrib0_cExp3_447 : contrib0 (cExp 3) (S6.mk 12 1 2 10 3 0) = [] := by rfl
lemma contrib0_cExp3_448 : contrib0 (cExp 3) (S6.mk 12 1 4 4 5 2) = [] := by rfl
lemma contrib0_cExp3_449 : contrib0 (cExp 3) (S6.mk 12 1 6 4 1 4) = [(S6.mk 5 0 0 3 1 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 0 0 3 1 4, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_450 : contrib0 (cExp 3) (S6.mk 12 1 8 4 3 0) = [(S6.mk 5 0 2 3 3 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 0 2 3 3 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_451 : contrib0 (cExp 3) (S6.mk 12 2 1 2 0 11) = [] := by rfl
lemma contrib0_cExp3_452 : contrib0 (cExp 3) (S6.mk 12 2 3 2 2 7) = [] := by rfl
lemma contrib0_cExp3_453 : contrib0 (cExp 3) (S6.mk 12 2 3 2 8 1) = [] := by rfl
lemma contrib0_cExp3_454 : contrib0 (cExp 3) (S6.mk 12 2 3 8 2 1) = [] := by rfl
lemma contrib0_cExp3_455 : contrib0 (cExp 3) (S6.mk 12 2 5 2 4 3) = [] := by rfl
lemma contrib0_cExp3_456 : contrib0 (cExp 3) (S6.mk 12 2 9 2 2 1) = [(S6.mk 5 1 3 1 2 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 8 0 3 0 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 5 1 3 1 2 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 8 0 3 0 1 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 10 1 0 0 2 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_457 : contrib0 (cExp 3) (S6.mk 12 3 0 0 3 10) = [] := by rfl
lemma contrib0_cExp3_458 : contrib0 (cExp 3) (S6.mk 12 3 0 0 9 4) = [] := by rfl
lemma contrib0_cExp3_459 : contrib0 (cExp 3) (S6.mk 12 3 0 6 3 4) = [] := by rfl
lemma contrib0_cExp3_460 : contrib0 (cExp 3) (S6.mk 12 3 2 0 5 6) = [] := by rfl
lemma contrib0_cExp3_461 : contrib0 (cExp 3) (S6.mk 12 3 2 0 11 0) = [] := by rfl
lemma contrib0_cExp3_462 : contrib0 (cExp 3) (S6.mk 12 3 2 6 5 0) = [] := by rfl
lemma contrib0_cExp3_463 : contrib0 (cExp 3) (S6.mk 12 3 4 0 1 8) = [] := by rfl
lemma contrib0_cExp3_464 : contrib0 (cExp 3) (S6.mk 12 3 4 0 7 2) = [] := by rfl
lemma contrib0_cExp3_465 : contrib0 (cExp 3) (S6.mk 12 3 4 6 1 2) = [] := by rfl
lemma contrib0_cExp3_466 : contrib0 (cExp 3) (S6.mk 12 3 6 0 3 4) = [] := by rfl
lemma contrib0_cExp3_467 : contrib0 (cExp 3) (S6.mk 12 3 8 0 5 0) = [(S6.mk 8 3 2 0 0 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_468 : contrib0 (cExp 3) (S6.mk 12 3 10 0 1 2) = [(S6.mk 8 0 3 0 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_469 : contrib0 (cExp 3) (S6.mk 12 4 1 4 2 5) = [] := by rfl
lemma contrib0_cExp3_470 : contrib0 (cExp 3) (S6.mk 12 4 3 4 4 1) = [] := by rfl
lemma contrib0_cExp3_471 : contrib0 (cExp 3) (S6.mk 12 4 5 4 0 3) = [] := by rfl
lemma contrib0_cExp3_472 : contrib0 (cExp 3) (S6.mk 12 5 0 2 5 4) = [] := by rfl
lemma contrib0_cExp3_473 : contrib0 (cExp 3) (S6.mk 12 5 2 2 1 6) = [] := by rfl
lemma contrib0_cExp3_474 : contrib0 (cExp 3) (S6.mk 12 5 2 2 7 0) = [] := by rfl
lemma contrib0_cExp3_475 : contrib0 (cExp 3) (S6.mk 12 5 2 8 1 0) = [] := by rfl
lemma contrib0_cExp3_476 : contrib0 (cExp 3) (S6.mk 12 5 4 2 3 2) = [] := by rfl
lemma contrib0_cExp3_477 : contrib0 (cExp 3) (S6.mk 12 5 8 2 1 0) = [(S6.mk 5 4 2 1 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 8 3 2 0 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 5 4 2 1 1 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 8 3 2 0 0 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_478 : contrib0 (cExp 3) (S6.mk 12 6 1 0 4 5) = [] := by rfl
lemma contrib0_cExp3_479 : contrib0 (cExp 3) (S6.mk 12 6 3 0 0 7) = [] := by rfl
lemma contrib0_cExp3_480 : contrib0 (cExp 3) (S6.mk 12 6 3 0 6 1) = [] := by rfl
lemma contrib0_cExp3_481 : contrib0 (cExp 3) (S6.mk 12 6 3 6 0 1) = [] := by rfl
lemma contrib0_cExp3_482 : contrib0 (cExp 3) (S6.mk 12 6 5 0 2 3) = [] := by rfl
lemma contrib0_cExp3_483 : contrib0 (cExp 3) (S6.mk 12 6 9 0 0 1) = [(S6.mk 8 3 2 0 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_484 : contrib0 (cExp 3) (S6.mk 12 7 0 4 1 4) = [] := by rfl
lemma contrib0_cExp3_485 : contrib0 (cExp 3) (S6.mk 12 7 2 4 3 0) = [] := by rfl
lemma contrib0_cExp3_486 : contrib0 (cExp 3) (S6.mk 12 8 1 2 0 5) = [] := by rfl
lemma contrib0_cExp3_487 : contrib0 (cExp 3) (S6.mk 12 8 3 2 2 1) = [] := by rfl
lemma contrib0_cExp3_488 : contrib0 (cExp 3) (S6.mk 12 9 0 0 3 4) = [] := by rfl
lemma contrib0_cExp3_489 : contrib0 (cExp 3) (S6.mk 12 9 2 0 5 0) = [] := by rfl
lemma contrib0_cExp3_490 : contrib0 (cExp 3) (S6.mk 12 9 4 0 1 2) = [] := by rfl
lemma contrib0_cExp3_491 : contrib0 (cExp 3) (S6.mk 12 11 2 2 1 0) = [] := by rfl
lemma contrib0_cExp3_492 : contrib0 (cExp 3) (S6.mk 12 12 3 0 0 1) = [] := by rfl
lemma contrib0_cExp3_493 : contrib0 (cExp 3) (S6.mk 13 0 0 1 6 8) = [] := by rfl
lemma contrib0_cExp3_494 : contrib0 (cExp 3) (S6.mk 13 0 0 1 12 2) = [] := by rfl
lemma contrib0_cExp3_495 : contrib0 (cExp 3) (S6.mk 13 0 0 7 0 8) = [] := by rfl
lemma contrib0_cExp3_496 : contrib0 (cExp 3) (S6.mk 13 0 0 7 6 2) = [] := by rfl
lemma contrib0_cExp3_497 : contrib0 (cExp 3) (S6.mk 13 0 2 1 2 10) = [] := by rfl
lemma contrib0_cExp3_498 : contrib0 (cExp 3) (S6.mk 13 0 2 1 8 4) = [] := by rfl
lemma contrib0_cExp3_499 : contrib0 (cExp 3) (S6.mk 13 0 2 7 2 4) = [] := by rfl
lemma contrib0_cExp3_500 : contrib0 (cExp 3) (S6.mk 13 0 4 1 4 6) = [] := by rfl
lemma contrib0_cExp3_501 : contrib0 (cExp 3) (S6.mk 13 0 4 1 10 0) = [] := by rfl
lemma contrib0_cExp3_502 : contrib0 (cExp 3) (S6.mk 13 0 4 7 4 0) = [] := by rfl
lemma contrib0_cExp3_503 : contrib0 (cExp 3) (S6.mk 13 0 6 1 0 8) = [] := by rfl
lemma contrib0_cExp3_504 : contrib0 (cExp 3) (S6.mk 13 0 6 1 6 2) = [(S6.mk 9 0 0 1 1 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_505 : contrib0 (cExp 3) (S6.mk 13 0 6 7 0 2) = [] := by rfl
lemma contrib0_cExp3_506 : contrib0 (cExp 3) (S6.mk 13 0 8 1 2 4) = [] := by rfl
lemma contrib0_cExp3_507 : contrib0 (cExp 3) (S6.mk 13 0 10 1 4 0) = [] := by rfl
lemma contrib0_cExp3_508 : contrib0 (cExp 3) (S6.mk 13 0 12 1 0 2) = [] := by rfl
lemma contrib0_cExp3_509 : contrib0 (cExp 3) (S6.mk 13 1 1 5 5 3) = [] := by rfl
lemma contrib0_cExp3_510 : contrib0 (cExp 3) (S6.mk 13 1 3 5 1 5) = [] := by rfl
lemma contrib0_cExp3_511 : contrib0 (cExp 3) (S6.mk 13 1 5 5 3 1) = [] := by rfl
lemma contrib0_cExp3_512 : contrib0 (cExp 3) (S6.mk 13 2 0 3 2 8) = [] := by rfl
lemma contrib0_cExp3_513 : contrib0 (cExp 3) (S6.mk 13 2 0 3 8 2) = [] := by rfl
lemma contrib0_cExp3_514 : contrib0 (cExp 3) (S6.mk 13 2 0 9 2 2) = [] := by rfl
lemma contrib0_cExp3_515 : contrib0 (cExp 3) (S6.mk 13 2 2 3 4 4) = [] := by rfl
lemma contrib0_cExp3_516 : contrib0 (cExp 3) (S6.mk 13 2 4 3 0 6) = [] := by rfl
lemma contrib0_cExp3_517 : contrib0 (cExp 3) (S6.mk 13 2 4 3 6 0) = [] := by rfl
lemma contrib0_cExp3_518 : contrib0 (cExp 3) (S6.mk 13 2 4 9 0 0) = [] := by rfl
lemma contrib0_cExp3_519 : contrib0 (cExp 3) (S6.mk 13 2 6 3 2 2) = [(S6.mk 6 1 0 2 2 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 9 0 0 1 1 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 6 1 0 2 2 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 9 0 0 1 1 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_520 : contrib0 (cExp 3) (S6.mk 13 2 10 3 0 0) = [(S6.mk 6 1 4 2 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 1 4 2 0 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_521 : contrib0 (cExp 3) (S6.mk 13 3 1 1 1 9) = [] := by rfl
lemma contrib0_cExp3_522 : contrib0 (cExp 3) (S6.mk 13 3 1 1 7 3) = [] := by rfl
lemma contrib0_cExp3_523 : contrib0 (cExp 3) (S6.mk 13 3 1 7 1 3) = [] := by rfl
lemma contrib0_cExp3_524 : contrib0 (cExp 3) (S6.mk 13 3 3 1 3 5) = [] := by rfl
lemma contrib0_cExp3_525 : contrib0 (cExp 3) (S6.mk 13 3 5 1 5 1) = [] := by rfl
lemma contrib0_cExp3_526 : contrib0 (cExp 3) (S6.mk 13 3 7 1 1 3) = [(S6.mk 6 2 1 0 1 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 9 0 0 1 1 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 2 1 0 1 3, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_527 : contrib0 (cExp 3) (S6.mk 13 4 0 5 4 2) = [] := by rfl
lemma contrib0_cExp3_528 : contrib0 (cExp 3) (S6.mk 13 4 2 5 0 4) = [] := by rfl
lemma contrib0_cExp3_529 : contrib0 (cExp 3) (S6.mk 13 4 4 5 2 0) = [] := by rfl
lemma contrib0_cExp3_530 : contrib0 (cExp 3) (S6.mk 13 5 1 3 3 3) = [] := by rfl
lemma contrib0_cExp3_531 : contrib0 (cExp 3) (S6.mk 13 5 5 3 1 1) = [] := by rfl
lemma contrib0_cExp3_532 : contrib0 (cExp 3) (S6.mk 13 6 0 1 0 8) = [] := by rfl
lemma contrib0_cExp3_533 : contrib0 (cExp 3) (S6.mk 13 6 0 1 6 2) = [] := by rfl
lemma contrib0_cExp3_534 : contrib0 (cExp 3) (S6.mk 13 6 0 7 0 2) = [] := by rfl
lemma contrib0_cExp3_535 : contrib0 (cExp 3) (S6.mk 13 6 2 1 2 4) = [] := by rfl
lemma contrib0_cExp3_536 : contrib0 (cExp 3) (S6.mk 13 6 4 1 4 0) = [] := by rfl
lemma contrib0_cExp3_537 : contrib0 (cExp 3) (S6.mk 13 6 6 1 0 2) = [(S6.mk 6 5 0 0 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 5 0 0 0 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_538 : contrib0 (cExp 3) (S6.mk 13 8 0 3 2 2) = [] := by rfl
lemma contrib0_cExp3_539 : contrib0 (cExp 3) (S6.mk 13 8 4 3 0 0) = [] := by rfl
lemma contrib0_cExp3_540 : contrib0 (cExp 3) (S6.mk 13 9 1 1 1 3) = [] := by rfl
lemma contrib0_cExp3_541 : contrib0 (cExp 3) (S6.mk 13 12 0 1 0 2) = [] := by rfl
lemma contrib0_cExp3_542 : contrib0 (cExp 3) (S6.mk 14 0 1 2 4 7) = [] := by rfl
lemma contrib0_cExp3_543 : contrib0 (cExp 3) (S6.mk 14 0 1 2 10 1) = [] := by rfl
lemma contrib0_cExp3_544 : contrib0 (cExp 3) (S6.mk 14 0 1 8 4 1) = [] := by rfl
lemma contrib0_cExp3_545 : contrib0 (cExp 3) (S6.mk 14 0 3 2 0 9) = [] := by rfl
lemma contrib0_cExp3_546 : contrib0 (cExp 3) (S6.mk 14 0 3 2 6 3) = [] := by rfl
lemma contrib0_cExp3_547 : contrib0 (cExp 3) (S6.mk 14 0 3 8 0 3) = [] := by rfl
lemma contrib0_cExp3_548 : contrib0 (cExp 3) (S6.mk 14 0 5 2 2 5) = [] := by rfl
lemma contrib0_cExp3_549 : contrib0 (cExp 3) (S6.mk 14 0 7 2 4 1) = [] := by rfl
lemma contrib0_cExp3_550 : contrib0 (cExp 3) (S6.mk 14 0 9 2 0 3) = [] := by rfl
lemma contrib0_cExp3_551 : contrib0 (cExp 3) (S6.mk 14 1 0 0 1 12) = [] := by rfl
lemma contrib0_cExp3_552 : contrib0 (cExp 3) (S6.mk 14 1 0 0 7 6) = [] := by rfl
lemma contrib0_cExp3_553 : contrib0 (cExp 3) (S6.mk 14 1 0 0 13 0) = [] := by rfl
lemma contrib0_cExp3_554 : contrib0 (cExp 3) (S6.mk 14 1 0 6 1 6) = [] := by rfl
lemma contrib0_cExp3_555 : contrib0 (cExp 3) (S6.mk 14 1 0 6 7 0) = [] := by rfl
lemma contrib0_cExp3_556 : contrib0 (cExp 3) (S6.mk 14 1 0 12 1 0) = [] := by rfl
lemma contrib0_cExp3_557 : contrib0 (cExp 3) (S6.mk 14 1 2 0 3 8) = [] := by rfl
lemma contrib0_cExp3_558 : contrib0 (cExp 3) (S6.mk 14 1 2 0 9 2) = [] := by rfl
lemma contrib0_cExp3_559 : contrib0 (cExp 3) (S6.mk 14 1 2 6 3 2) = [] := by rfl
lemma contrib0_cExp3_560 : contrib0 (cExp 3) (S6.mk 14 1 4 0 5 4) = [] := by rfl
lemma contrib0_cExp3_561 : contrib0 (cExp 3) (S6.mk 14 1 6 0 1 6) = [] := by rfl
lemma contrib0_cExp3_562 : contrib0 (cExp 3) (S6.mk 14 1 6 0 7 0) = [(S6.mk 10 1 0 0 2 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_563 : contrib0 (cExp 3) (S6.mk 14 1 6 6 1 0) = [(S6.mk 7 0 0 5 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 0 0 5 1 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_564 : contrib0 (cExp 3) (S6.mk 14 1 8 0 3 2) = [] := by rfl
lemma contrib0_cExp3_565 : contrib0 (cExp 3) (S6.mk 14 1 12 0 1 0) = [] := by rfl
lemma contrib0_cExp3_566 : contrib0 (cExp 3) (S6.mk 14 2 1 4 0 7) = [] := by rfl
lemma contrib0_cExp3_567 : contrib0 (cExp 3) (S6.mk 14 2 1 4 6 1) = [] := by rfl
lemma contrib0_cExp3_568 : contrib0 (cExp 3) (S6.mk 14 2 1 10 0 1) = [] := by rfl
lemma contrib0_cExp3_569 : contrib0 (cExp 3) (S6.mk 14 2 3 4 2 3) = [] := by rfl
lemma contrib0_cExp3_570 : contrib0 (cExp 3) (S6.mk 14 2 7 4 0 1) = [(S6.mk 7 1 1 3 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 1 1 3 0 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_571 : contrib0 (cExp 3) (S6.mk 14 3 0 2 3 6) = [] := by rfl
lemma contrib0_cExp3_572 : contrib0 (cExp 3) (S6.mk 14 3 0 2 9 0) = [] := by rfl
lemma contrib0_cExp3_573 : contrib0 (cExp 3) (S6.mk 14 3 0 8 3 0) = [] := by rfl
lemma contrib0_cExp3_574 : contrib0 (cExp 3) (S6.mk 14 3 2 2 5 2) = [] := by rfl
lemma contrib0_cExp3_575 : contrib0 (cExp 3) (S6.mk 14 3 4 2 1 4) = [] := by rfl
lemma contrib0_cExp3_576 : contrib0 (cExp 3) (S6.mk 14 3 6 2 3 0) = [(S6.mk 7 2 0 1 3 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 10 1 0 0 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 7 2 0 1 3 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 10 1 0 0 2 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_577 : contrib0 (cExp 3) (S6.mk 14 4 1 0 2 7) = [] := by rfl
lemma contrib0_cExp3_578 : contrib0 (cExp 3) (S6.mk 14 4 1 0 8 1) = [] := by rfl
lemma contrib0_cExp3_579 : contrib0 (cExp 3) (S6.mk 14 4 1 6 2 1) = [] := by rfl
lemma contrib0_cExp3_580 : contrib0 (cExp 3) (S6.mk 14 4 3 0 4 3) = [] := by rfl
lemma contrib0_cExp3_581 : contrib0 (cExp 3) (S6.mk 14 4 5 0 0 5) = [] := by rfl
lemma contrib0_cExp3_582 : contrib0 (cExp 3) (S6.mk 14 4 7 0 2 1) = [(S6.mk 10 1 0 0 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp3_583 : contrib0 (cExp 3) (S6.mk 14 5 0 4 5 0) = [] := by rfl
lemma contrib0_cExp3_584 : contrib0 (cExp 3) (S6.mk 14 5 2 4 1 2) = [] := by rfl
lemma contrib0_cExp3_585 : contrib0 (cExp 3) (S6.mk 14 6 1 2 4 1) = [] := by rfl
lemma contrib0_cExp3_586 : contrib0 (cExp 3) (S6.mk 14 6 3 2 0 3) = [] := by rfl
lemma contrib0_cExp3_587 : contrib0 (cExp 3) (S6.mk 14 7 0 0 1 6) = [] := by rfl
lemma contrib0_cExp3_588 : contrib0 (cExp 3) (S6.mk 14 7 0 0 7 0) = [] := by rfl
lemma contrib0_cExp3_589 : contrib0 (cExp 3) (S6.mk 14 7 0 6 1 0) = [] := by rfl
lemma contrib0_cExp3_590 : contrib0 (cExp 3) (S6.mk 14 7 2 0 3 2) = [] := by rfl
lemma contrib0_cExp3_591 : contrib0 (cExp 3) (S6.mk 14 7 6 0 1 0) = [] := by rfl
lemma contrib0_cExp3_592 : contrib0 (cExp 3) (S6.mk 14 8 1 4 0 1) = [] := by rfl
lemma contrib0_cExp3_593 : contrib0 (cExp 3) (S6.mk 14 9 0 2 3 0) = [] := by rfl
lemma contrib0_cExp3_594 : contrib0 (cExp 3) (S6.mk 14 10 1 0 2 1) = [] := by rfl
lemma contrib0_cExp3_595 : contrib0 (cExp 3) (S6.mk 14 13 0 0 1 0) = [] := by rfl
lemma contrib0_cExp3_596 : contrib0 (cExp 3) (S6.mk 15 0 0 3 0 10) = [] := by rfl
lemma contrib0_cExp3_597 : contrib0 (cExp 3) (S6.mk 15 0 0 3 6 4) = [] := by rfl
lemma contrib0_cExp3_598 : contrib0 (cExp 3) (S6.mk 15 0 2 3 2 6) = [] := by rfl
lemma contrib0_cExp3_599 : contrib0 (cExp 3) (S6.mk 15 0 2 3 8 0) = [] := by rfl
lemma contrib0_cExp3_600 : contrib0 (cExp 3) (S6.mk 15 0 2 9 2 0) = [] := by rfl
lemma contrib0_cExp3_601 : contrib0 (cExp 3) (S6.mk 15 0 4 3 4 2) = [] := by rfl
lemma contrib0_cExp3_602 : contrib0 (cExp 3) (S6.mk 15 0 6 3 0 4) = [] := by rfl
lemma contrib0_cExp3_603 : contrib0 (cExp 3) (S6.mk 15 0 8 3 2 0) = [] := by rfl
lemma contrib0_cExp3_604 : contrib0 (cExp 3) (S6.mk 15 1 1 1 5 5) = [] := by rfl
lemma contrib0_cExp3_605 : contrib0 (cExp 3) (S6.mk 15 1 3 1 1 7) = [] := by rfl
lemma contrib0_cExp3_606 : contrib0 (cExp 3) (S6.mk 15 1 3 1 7 1) = [] := by rfl
lemma contrib0_cExp3_607 : contrib0 (cExp 3) (S6.mk 15 1 3 7 1 1) = [] := by rfl
lemma contrib0_cExp3_608 : contrib0 (cExp 3) (S6.mk 15 1 5 1 3 3) = [] := by rfl
lemma contrib0_cExp3_609 : contrib0 (cExp 3) (S6.mk 15 1 9 1 1 1) = [(S6.mk 8 0 3 0 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 8 0 3 0 1 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_610 : contrib0 (cExp 3) (S6.mk 15 2 0 5 2 4) = [] := by rfl
lemma contrib0_cExp3_611 : contrib0 (cExp 3) (S6.mk 15 2 2 5 4 0) = [] := by rfl
lemma contrib0_cExp3_612 : contrib0 (cExp 3) (S6.mk 15 2 4 5 0 2) = [] := by rfl
lemma contrib0_cExp3_613 : contrib0 (cExp 3) (S6.mk 15 3 1 3 1 5) = [] := by rfl
lemma contrib0_cExp3_614 : contrib0 (cExp 3) (S6.mk 15 3 3 3 3 1) = [] := by rfl
lemma contrib0_cExp3_615 : contrib0 (cExp 3) (S6.mk 15 4 0 1 4 4) = [] := by rfl
lemma contrib0_cExp3_616 : contrib0 (cExp 3) (S6.mk 15 4 2 1 0 6) = [] := by rfl
lemma contrib0_cExp3_617 : contrib0 (cExp 3) (S6.mk 15 4 2 1 6 0) = [] := by rfl
lemma contrib0_cExp3_618 : contrib0 (cExp 3) (S6.mk 15 4 2 7 0 0) = [] := by rfl
lemma contrib0_cExp3_619 : contrib0 (cExp 3) (S6.mk 15 4 4 1 2 2) = [] := by rfl
lemma contrib0_cExp3_620 : contrib0 (cExp 3) (S6.mk 15 4 8 1 0 0) = [(S6.mk 8 3 2 0 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 8 3 2 0 0 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_621 : contrib0 (cExp 3) (S6.mk 15 6 0 3 0 4) = [] := by rfl
lemma contrib0_cExp3_622 : contrib0 (cExp 3) (S6.mk 15 6 2 3 2 0) = [] := by rfl
lemma contrib0_cExp3_623 : contrib0 (cExp 3) (S6.mk 15 7 3 1 1 1) = [] := by rfl
lemma contrib0_cExp3_624 : contrib0 (cExp 3) (S6.mk 15 10 2 1 0 0) = [] := by rfl
lemma contrib0_cExp3_625 : contrib0 (cExp 3) (S6.mk 16 0 1 4 4 3) = [] := by rfl
lemma contrib0_cExp3_626 : contrib0 (cExp 3) (S6.mk 16 0 3 4 0 5) = [] := by rfl
lemma contrib0_cExp3_627 : contrib0 (cExp 3) (S6.mk 16 0 5 4 2 1) = [] := by rfl
lemma contrib0_cExp3_628 : contrib0 (cExp 3) (S6.mk 16 1 0 2 1 8) = [] := by rfl
lemma contrib0_cExp3_629 : contrib0 (cExp 3) (S6.mk 16 1 0 2 7 2) = [] := by rfl
lemma contrib0_cExp3_630 : contrib0 (cExp 3) (S6.mk 16 1 0 8 1 2) = [] := by rfl
lemma contrib0_cExp3_631 : contrib0 (cExp 3) (S6.mk 16 1 2 2 3 4) = [] := by rfl
lemma contrib0_cExp3_632 : contrib0 (cExp 3) (S6.mk 16 1 4 2 5 0) = [] := by rfl
lemma contrib0_cExp3_633 : contrib0 (cExp 3) (S6.mk 16 1 6 2 1 2) = [(S6.mk 9 0 0 1 1 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 9 0 0 1 1 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_634 : contrib0 (cExp 3) (S6.mk 16 2 1 0 0 9) = [] := by rfl
lemma contrib0_cExp3_635 : contrib0 (cExp 3) (S6.mk 16 2 1 0 6 3) = [] := by rfl
lemma contrib0_cExp3_636 : contrib0 (cExp 3) (S6.mk 16 2 1 6 0 3) = [] := by rfl
lemma contrib0_cExp3_637 : contrib0 (cExp 3) (S6.mk 16 2 3 0 2 5) = [] := by rfl
lemma contrib0_cExp3_638 : contrib0 (cExp 3) (S6.mk 16 2 5 0 4 1) = [] := by rfl
lemma contrib0_cExp3_639 : contrib0 (cExp 3) (S6.mk 16 2 7 0 0 3) = [] := by rfl
lemma contrib0_cExp3_640 : contrib0 (cExp 3) (S6.mk 16 3 0 4 3 2) = [] := by rfl
lemma contrib0_cExp3_641 : contrib0 (cExp 3) (S6.mk 16 3 4 4 1 0) = [] := by rfl
lemma contrib0_cExp3_642 : contrib0 (cExp 3) (S6.mk 16 4 1 2 2 3) = [] := by rfl
lemma contrib0_cExp3_643 : contrib0 (cExp 3) (S6.mk 16 4 5 2 0 1) = [] := by rfl
lemma contrib0_cExp3_644 : contrib0 (cExp 3) (S6.mk 16 5 0 0 5 2) = [] := by rfl
lemma contrib0_cExp3_645 : contrib0 (cExp 3) (S6.mk 16 5 2 0 1 4) = [] := by rfl
lemma contrib0_cExp3_646 : contrib0 (cExp 3) (S6.mk 16 5 4 0 3 0) = [] := by rfl
lemma contrib0_cExp3_647 : contrib0 (cExp 3) (S6.mk 16 7 0 2 1 2) = [] := by rfl
lemma contrib0_cExp3_648 : contrib0 (cExp 3) (S6.mk 16 8 1 0 0 3) = [] := by rfl
lemma contrib0_cExp3_649 : contrib0 (cExp 3) (S6.mk 17 0 0 5 0 6) = [] := by rfl
lemma contrib0_cExp3_650 : contrib0 (cExp 3) (S6.mk 17 0 0 5 6 0) = [] := by rfl
lemma contrib0_cExp3_651 : contrib0 (cExp 3) (S6.mk 17 0 0 11 0 0) = [] := by rfl
lemma contrib0_cExp3_652 : contrib0 (cExp 3) (S6.mk 17 0 2 5 2 2) = [] := by rfl
lemma contrib0_cExp3_653 : contrib0 (cExp 3) (S6.mk 17 0 6 5 0 0) = [] := by rfl
lemma contrib0_cExp3_654 : contrib0 (cExp 3) (S6.mk 17 1 1 3 5 1) = [] := by rfl
lemma contrib0_cExp3_655 : contrib0 (cExp 3) (S6.mk 17 1 3 3 1 3) = [] := by rfl
lemma contrib0_cExp3_656 : contrib0 (cExp 3) (S6.mk 17 2 0 1 2 6) = [] := by rfl
lemma contrib0_cExp3_657 : contrib0 (cExp 3) (S6.mk 17 2 0 1 8 0) = [] := by rfl
lemma contrib0_cExp3_658 : contrib0 (cExp 3) (S6.mk 17 2 0 7 2 0) = [] := by rfl
lemma contrib0_cExp3_659 : contrib0 (cExp 3) (S6.mk 17 2 2 1 4 2) = [] := by rfl
lemma contrib0_cExp3_660 : contrib0 (cExp 3) (S6.mk 17 2 4 1 0 4) = [] := by rfl
lemma contrib0_cExp3_661 : contrib0 (cExp 3) (S6.mk 17 2 6 1 2 0) = [(S6.mk 10 1 0 0 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 10 1 0 0 2 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp3_662 : contrib0 (cExp 3) (S6.mk 17 3 1 5 1 1) = [] := by rfl
lemma contrib0_cExp3_663 : contrib0 (cExp 3) (S6.mk 17 4 0 3 4 0) = [] := by rfl
lemma contrib0_cExp3_664 : contrib0 (cExp 3) (S6.mk 17 4 2 3 0 2) = [] := by rfl
lemma contrib0_cExp3_665 : contrib0 (cExp 3) (S6.mk 17 5 1 1 3 1) = [] := by rfl
lemma contrib0_cExp3_666 : contrib0 (cExp 3) (S6.mk 17 6 0 5 0 0) = [] := by rfl
lemma contrib0_cExp3_667 : contrib0 (cExp 3) (S6.mk 17 8 0 1 2 0) = [] := by rfl
lemma contrib0_cExp3_668 : contrib0 (cExp 3) (S6.mk 18 0 1 0 4 5) = [] := by rfl
lemma contrib0_cExp3_669 : contrib0 (cExp 3) (S6.mk 18 0 3 0 0 7) = [] := by rfl
lemma contrib0_cExp3_670 : contrib0 (cExp 3) (S6.mk 18 0 3 0 6 1) = [] := by rfl
lemma contrib0_cExp3_671 : contrib0 (cExp 3) (S6.mk 18 0 3 6 0 1) = [] := by rfl
lemma contrib0_cExp3_672 : contrib0 (cExp 3) (S6.mk 18 0 5 0 2 3) = [] := by rfl
lemma contrib0_cExp3_673 : contrib0 (cExp 3) (S6.mk 18 0 9 0 0 1) = [] := by rfl
lemma contrib0_cExp3_674 : contrib0 (cExp 3) (S6.mk 18 1 0 4 1 4) = [] := by rfl
lemma contrib0_cExp3_675 : contrib0 (cExp 3) (S6.mk 18 1 2 4 3 0) = [] := by rfl
lemma contrib0_cExp3_676 : contrib0 (cExp 3) (S6.mk 18 2 1 2 0 5) = [] := by rfl
lemma contrib0_cExp3_677 : contrib0 (cExp 3) (S6.mk 18 2 3 2 2 1) = [] := by rfl
lemma contrib0_cExp3_678 : contrib0 (cExp 3) (S6.mk 18 3 0 0 3 4) = [] := by rfl
lemma contrib0_cExp3_679 : contrib0 (cExp 3) (S6.mk 18 3 2 0 5 0) = [] := by rfl
lemma contrib0_cExp3_680 : contrib0 (cExp 3) (S6.mk 18 3 4 0 1 2) = [] := by rfl
lemma contrib0_cExp3_681 : contrib0 (cExp 3) (S6.mk 18 5 2 2 1 0) = [] := by rfl
lemma contrib0_cExp3_682 : contrib0 (cExp 3) (S6.mk 18 6 3 0 0 1) = [] := by rfl
lemma contrib0_cExp3_683 : contrib0 (cExp 3) (S6.mk 19 0 0 1 0 8) = [] := by rfl
lemma contrib0_cExp3_684 : contrib0 (cExp 3) (S6.mk 19 0 0 1 6 2) = [] := by rfl
lemma contrib0_cExp3_685 : contrib0 (cExp 3) (S6.mk 19 0 0 7 0 2) = [] := by rfl
lemma contrib0_cExp3_686 : contrib0 (cExp 3) (S6.mk 19 0 2 1 2 4) = [] := by rfl
lemma contrib0_cExp3_687 : contrib0 (cExp 3) (S6.mk 19 0 4 1 4 0) = [] := by rfl
lemma contrib0_cExp3_688 : contrib0 (cExp 3) (S6.mk 19 0 6 1 0 2) = [] := by rfl
lemma contrib0_cExp3_689 : contrib0 (cExp 3) (S6.mk 19 2 0 3 2 2) = [] := by rfl
lemma contrib0_cExp3_690 : contrib0 (cExp 3) (S6.mk 19 2 4 3 0 0) = [] := by rfl
lemma contrib0_cExp3_691 : contrib0 (cExp 3) (S6.mk 19 3 1 1 1 3) = [] := by rfl
lemma contrib0_cExp3_692 : contrib0 (cExp 3) (S6.mk 19 6 0 1 0 2) = [] := by rfl
lemma contrib0_cExp3_693 : contrib0 (cExp 3) (S6.mk 20 0 1 2 4 1) = [] := by rfl
lemma contrib0_cExp3_694 : contrib0 (cExp 3) (S6.mk 20 0 3 2 0 3) = [] := by rfl
lemma contrib0_cExp3_695 : contrib0 (cExp 3) (S6.mk 20 1 0 0 1 6) = [] := by rfl
lemma contrib0_cExp3_696 : contrib0 (cExp 3) (S6.mk 20 1 0 0 7 0) = [] := by rfl
lemma contrib0_cExp3_697 : contrib0 (cExp 3) (S6.mk 20 1 0 6 1 0) = [] := by rfl
lemma contrib0_cExp3_698 : contrib0 (cExp 3) (S6.mk 20 1 2 0 3 2) = [] := by rfl
lemma contrib0_cExp3_699 : contrib0 (cExp 3) (S6.mk 20 1 6 0 1 0) = [] := by rfl
lemma contrib0_cExp3_700 : contrib0 (cExp 3) (S6.mk 20 2 1 4 0 1) = [] := by rfl
lemma contrib0_cExp3_701 : contrib0 (cExp 3) (S6.mk 20 3 0 2 3 0) = [] := by rfl
lemma contrib0_cExp3_702 : contrib0 (cExp 3) (S6.mk 20 4 1 0 2 1) = [] := by rfl
lemma contrib0_cExp3_703 : contrib0 (cExp 3) (S6.mk 20 7 0 0 1 0) = [] := by rfl
lemma contrib0_cExp3_704 : contrib0 (cExp 3) (S6.mk 21 0 0 3 0 4) = [] := by rfl
lemma contrib0_cExp3_705 : contrib0 (cExp 3) (S6.mk 21 0 2 3 2 0) = [] := by rfl
lemma contrib0_cExp3_706 : contrib0 (cExp 3) (S6.mk 21 1 3 1 1 1) = [] := by rfl
lemma contrib0_cExp3_707 : contrib0 (cExp 3) (S6.mk 21 4 2 1 0 0) = [] := by rfl
lemma contrib0_cExp3_708 : contrib0 (cExp 3) (S6.mk 22 1 0 2 1 2) = [] := by rfl
lemma contrib0_cExp3_709 : contrib0 (cExp 3) (S6.mk 22 2 1 0 0 3) = [] := by rfl
lemma contrib0_cExp3_710 : contrib0 (cExp 3) (S6.mk 23 0 0 5 0 0) = [] := by rfl
lemma contrib0_cExp3_711 : contrib0 (cExp 3) (S6.mk 23 2 0 1 2 0) = [] := by rfl
lemma contrib0_cExp3_712 : contrib0 (cExp 3) (S6.mk 24 0 3 0 0 1) = [] := by rfl
lemma contrib0_cExp3_713 : contrib0 (cExp 3) (S6.mk 25 0 0 1 0 2) = [] := by rfl
lemma contrib0_cExp3_714 : contrib0 (cExp 3) (S6.mk 26 1 0 0 1 0) = [] := by rfl

end HodgeComputer.CycleQ2
